module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual bounded continuous and multiplier families are produced from
joint continuity and a uniform output tail. Neither boundedness nor norm
continuity of a pre-existing BCF/operator family is an input. -/

public section

open Real Set
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.UniformOutputTailBCF

/-- Compact parameter/output rectangles control the finite part; a genuine
uniform output tail controls the complete remaining half-line. -/
theorem exists_uniform_norm_bound {A : Type*} [MetricSpace A] [CompactSpace A]
    {Y : ℝ} (F : A → Ici Y → ℝ)
    (hF : Continuous (fun p : A × Ici Y => F p.1 p.2))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
      ∀ (a : A) (y : Ici Y), M ≤ (y : ℝ) → |F a y| ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : A) (y : Ici Y), ‖F a y‖ ≤ C := by
  obtain ⟨M, hM⟩ := htail 1 (by norm_num)
  let N : ℝ := max Y M
  let core : A × Icc Y N → ℝ := fun p => F p.1 ⟨(p.2 : ℝ), p.2.property.1⟩
  have hc : Continuous core := hF.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, (by linarith only [le_max_left (1 : ℝ) C]), ?_⟩
  intro a y
  by_cases hy : (y : ℝ) ≤ N
  · exact (hC (a, ⟨(y : ℝ), y.property, hy⟩) (mem_univ _)).trans (le_max_right _ _)
  · have ht := hM a y ((le_max_right Y M).trans (not_le.mp hy).le)
    exact (show ‖F a y‖ ≤ 1 by simpa only [Real.norm_eq_abs] using ht).trans (le_max_left _ _)

/-- One literal raw family produces actual BCF values and actual pointwise
multiplication operators, both continuous in their respective norms. -/
theorem exists_continuous_bcf_and_multiplier_family
    {A : Type*} [MetricSpace A] [CompactSpace A] {Y : ℝ}
    (F : A → Ici Y → ℝ)
    (hF : Continuous (fun p : A × Ici Y => F p.1 p.2))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
      ∀ (a : A) (y : Ici Y), M ≤ (y : ℝ) → |F a y| ≤ ε) :
    ∃ G : A → (Ici Y →ᵇ ℝ),
      (∀ (a : A) (y : Ici Y), G a y = F a y) ∧ Continuous G ∧
      ∃ T : A → ((Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ)),
        Continuous T ∧
        (∀ (a : A) (f : Ici Y →ᵇ ℝ) (y : Ici Y), T a f y = F a y * f y) ∧
        (∀ a : A, ‖T a‖ ≤ ‖G a‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_norm_bound F hF htail
  let G : A → (Ici Y →ᵇ ℝ) := fun a =>
    BoundedContinuousFunction.ofNormedAddCommGroup (F a)
      (hF.comp (continuous_const.prodMk continuous_id)) C (hbound a)
  have hG : Continuous G := by
    apply Metric.continuous_iff.mpr
    intro a ε hε
    obtain ⟨M, hM⟩ := htail (ε / 4) (by linarith only [hε])
    let N : ℝ := max Y M
    let core : A × Icc Y N → ℝ := fun p => F p.1 ⟨(p.2 : ℝ), p.2.property.1⟩
    have hc : Continuous core := hF.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
    have hu : UniformContinuous core := CompactSpace.uniformContinuous_of_continuous hc
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2)
      (by linarith only [hε])
    refine ⟨δ, hδ, ?_⟩
    intro b hba
    apply lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le (by linarith only [hε] : 0 ≤ ε / 2)).mpr ?_)
      (by linarith only [hε] : ε / 2 < ε)
    intro y
    change dist (F b y) (F a y) ≤ ε / 2
    by_cases hy : (y : ℝ) ≤ N
    · let z : Icc Y N := ⟨(y : ℝ), y.property, hy⟩
      have hd : dist (b, z) (a, z) < δ := by
        simpa only [Prod.dist_eq, dist_self, max_eq_left (show 0 ≤ dist b a from dist_nonneg)] using hba
      exact (hclose hd).le
    · have hMy : M ≤ (y : ℝ) :=
        (le_max_right Y M).trans (not_le.mp hy).le
      rw [Real.dist_eq]
      calc
        |F b y - F a y| ≤ |F b y| + |F a y| := abs_sub _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add (hM b y hMy) (hM a y hMy)
        _ = ε / 2 := by ring
  let T : A → ((Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ)) :=
    fun a => ContinuousLinearMap.mul ℝ (Ici Y →ᵇ ℝ) (G a)
  refine ⟨G, fun _ _ => rfl, hG, T, ?_, fun _ _ _ => rfl, ?_⟩
  · exact (ContinuousLinearMap.mul ℝ (Ici Y →ᵇ ℝ)).continuous.comp hG
  · intro a
    exact ContinuousLinearMap.opNorm_mul_apply_le ℝ (Ici Y →ᵇ ℝ) (G a)

end GiantVortex.UniformOutputTailBCF

end
