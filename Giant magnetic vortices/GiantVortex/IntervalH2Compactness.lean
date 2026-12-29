module

public import GiantVortex.IntervalH2Identification
public import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
@[expose] public section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal ContDiff UniformConvergence
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- Ascoli on a compact metric domain, with explicit pointwise bounds. -/
theorem exists_subsequence_continuousMap {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] [ProperSpace E]
    (f : ℕ → C(X, E)) (heq : Equicontinuous (fun n => (f n : X → E)))
    (hbound : ∀ x, ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M) :
    ∃ g : C(X, E), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  let 𝒦 : Set (Set X) := {K | IsCompact K}
  have hcover : ⋃₀ 𝒦 = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  let : T2Space (UniformOnFun X E 𝒦) := UniformOnFun.t2Space_of_covering hcover
  have hclosed : IsClosedEmbedding (UniformOnFun.ofFun 𝒦 ∘ (fun u : C(X, E) => (u : X → E))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  let S : Set C(X, E) := range f
  have hSeq : Equicontinuous (fun u : S => (u.val : X → E)) := by
    intro x V hV
    filter_upwards [heq x V hV] with y hy u
    obtain ⟨n, hn⟩ := u.property
    rw [← hn]
    exact hy n
  have hcompact : IsCompact (closure S) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun u : C(X, E) => (u : X → E)) (𝔖 := 𝒦) (s := S) (fun K hK => hK) hclosed
    · intro K _hK
      exact hSeq.equicontinuousOn K
    · intro K _hK x _hx
      obtain ⟨M, hM⟩ := hbound x
      refine ⟨Metric.closedBall (0 : E) M, isCompact_closedBall _ _, ?_⟩
      rintro u ⟨n, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hM n
  obtain ⟨g, _hg, φ, hφ, hconv⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (show f n ∈ S from mem_range_self n))
  exact ⟨g, φ, hφ, hconv⟩

omit [CompleteSpace F] in
/-- The integral of a continuous interval function depends continuously on that function. -/
theorem continuous_integral_extend (hab : a < b) (x y : ℝ) :
    Continuous (fun v : C(Icc a b, F) => ∫ t in x..y, extend hab v t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_eval.comp
    (continuous_fst.prodMk ((show Continuous (projIcc a b hab.le) from continuous_projIcc).comp continuous_snd))

/-- The fundamental-theorem relation is closed under uniform convergence of both components. -/
theorem integral_eq_of_tendsto_representatives (hab : a < b) (u : ℕ → IntervalH2 F a b)
    {f g : C(Icc a b, F)}
    (hf : Tendsto (fun n => representative hab 0 (u n)) atTop (𝓝 f))
    (hg : Tendsto (fun n => representative hab 1 (u n)) atTop (𝓝 g)) (x y : Icc a b) :
    (∫ t in (x : ℝ)..y, extend hab g t) = f y - f x := by
  have hi := ((continuous_integral_extend (F := F) hab x y).tendsto g).comp hg
  have hv := (((ContinuousMap.evalCLM ℝ y).continuous.tendsto f).comp hf).sub
    (((ContinuousMap.evalCLM ℝ x).continuous.tendsto f).comp hf)
  have he : (fun n => ∫ t in (x : ℝ)..y, extend hab (representative hab 1 (u n)) t) =
      (fun n => representative hab 0 (u n) y - representative hab 0 (u n) x) :=
    funext fun n => integral_representative hab (u n) x y
  change Tendsto (fun n => ∫ t in (x : ℝ)..y, extend hab (representative hab 1 (u n)) t) _ _ at hi
  rw [he] at hi
  exact tendsto_nhds_unique hi hv

/-- The uniform limit of the two components is a genuine C¹ jet, including endpoint derivatives. -/
theorem hasDerivWithinAt_of_integral_eq (hab : a < b) (f g : C(Icc a b, F))
    (hfg : ∀ x y : Icc a b, (∫ t in (x : ℝ)..y, extend hab g t) = f y - f x)
    (x : Icc a b) : HasDerivWithinAt (extend hab f) (g x) (Icc a b) x := by
  have : Fact ((x : ℝ) ∈ Icc a b) := ⟨x.property⟩
  have hg : ContinuousOn (extend hab g) (Icc a b) := (continuous_extend hab g).continuousOn
  have hp : HasDerivWithinAt (fun y => f ⟨a, le_rfl, hab.le⟩ + ∫ t in a..y, extend hab g t)
      (extend hab g x) (Icc a b) x :=
    (intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Icc_subset_Icc le_rfl x.property.2)).intervalIntegrable_of_Icc x.property.1)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x x.property)).const_add _
  rw [extend_apply] at hp
  apply hp.congr_of_mem _ x.property
  intro y hy
  rw [show extend hab f y = f ⟨y, hy⟩ from extend_apply hab f ⟨y, hy⟩,
    hfg ⟨a, le_rfl, hab.le⟩ ⟨y, hy⟩]
  abel

/-- Compact H²-to-C¹ embedding: one subsequence converges uniformly in value and derivative.
The finite-dimensional/proper target is essential; the domain has no boundary conditions. -/
theorem exists_c1_subsequence [ProperSpace F] (hab : a < b)
    (u : ℕ → IntervalH2 F a b) (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ f g : C(Icc a b, F), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => representative hab 0 (u (φ n))) atTop (𝓝 f) ∧
      Tendsto (fun n => representative hab 1 (u (φ n))) atTop (𝓝 g) ∧
      ∀ x : Icc a b, HasDerivWithinAt (extend hab f) (g x) (Icc a b) x := by
  let v : ℕ → C(Icc a b, F × F) := fun n =>
    (representative hab 0 (u n)).prodMk (representative hab 1 (u n))
  have heq : Equicontinuous (fun n => (v n : Icc a b → F × F)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => Real.sqrt t * M)
    · simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mul_const M
    · intro x y n
      simp only [v, ContinuousMap.prod_eval, dist_eq_norm, Subtype.dist_eq]
      have h (i : Fin 2) := (norm_representative_sub_le hab i (u n) y x).trans
        (mul_le_mul_of_nonneg_left (hM n) (Real.sqrt_nonneg _))
      exact max_le (h 0) (h 1)
  have hb : ∀ x, ∃ B : ℝ, ∀ n, ‖v n x‖ ≤ B := by
    intro x
    refine ⟨traceConstant a b * M, fun n => ?_⟩
    exact (norm_cauchyTrace_le hab x (u n)).trans
      (mul_le_mul_of_nonneg_left (hM n) (traceConstant_nonneg hab))
  obtain ⟨G, φ, hφ, hG⟩ := exists_subsequence_continuousMap v heq hb
  let P : C(Icc a b, F × F) →L[ℝ] C(Icc a b, F) :=
    ContinuousLinearMap.compLeftContinuous ℝ (Icc a b) (ContinuousLinearMap.fst ℝ F F)
  let Q : C(Icc a b, F × F) →L[ℝ] C(Icc a b, F) :=
    ContinuousLinearMap.compLeftContinuous ℝ (Icc a b) (ContinuousLinearMap.snd ℝ F F)
  have hf : Tendsto (fun n => representative hab 0 (u (φ n))) atTop (𝓝 (P G)) :=
    (P.continuous.tendsto G).comp hG
  have hg : Tendsto (fun n => representative hab 1 (u (φ n))) atTop (𝓝 (Q G)) :=
    (Q.continuous.tendsto G).comp hG
  exact ⟨P G, Q G, φ, hφ, hf, hg, hasDerivWithinAt_of_integral_eq hab (P G) (Q G)
    (integral_eq_of_tendsto_representatives hab (u ∘ φ) hf hg)⟩

end GiantVortex.IntervalH2Analysis
end
