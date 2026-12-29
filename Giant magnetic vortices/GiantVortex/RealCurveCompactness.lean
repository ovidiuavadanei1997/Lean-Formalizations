module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# One subsequence converging on every bounded real interval

This ordinary analytic helper assumes actual equicontinuity of a supplied
sequence of continuous real four-vector curves and a bound on its values at
each real point. Ascoli gives compact closure in the compact-open topology.
Metrizability of the continuous-map space then gives one subsequence, and
compact-open convergence is uniform on every compact interval.

No differential equation, source family, selected physical profile, endpoint
condition or extra compactness premise is present.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Topology UniformConvergence

namespace GiantVortex.RealCurveCompactness

/-- Actual equicontinuity and pointwise norm bounds produce one continuous
limit and one increasing subsequence, uniform on every real compact interval.
The subsequence is chosen before the universally quantified interval size. -/
theorem exists_strictMono_tendstoUniformlyOn_Icc
    (f : ℕ → C(ℝ, Fin 4 → ℝ))
    (heq : Equicontinuous (fun n => (f n : ℝ → Fin 4 → ℝ)))
    (hbound : ∀ x : ℝ, ∃ M : ℝ, ∀ n : ℕ, ‖f n x‖ ≤ M) :
    ∃ g : C(ℝ, Fin 4 → ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ T : ℝ, TendstoUniformlyOn
        (fun n => (f (φ n) : ℝ → Fin 4 → ℝ)) (g : ℝ → Fin 4 → ℝ)
        atTop (Icc (-T) T) := by
  let 𝒦 : Set (Set ℝ) := {K | IsCompact K}
  have hcover : ⋃₀ 𝒦 = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  let : T2Space (UniformOnFun ℝ (Fin 4 → ℝ) 𝒦) :=
    UniformOnFun.t2Space_of_covering hcover
  have : CompleteSpace C(ℝ, Fin 4 → ℝ) := inferInstance
  have : MetrizableSpace C(ℝ, Fin 4 → ℝ) := inferInstance
  have hclosed : IsClosedEmbedding
      (UniformOnFun.ofFun 𝒦 ∘
        (fun u : C(ℝ, Fin 4 → ℝ) => (u : ℝ → Fin 4 → ℝ))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  let S : Set C(ℝ, Fin 4 → ℝ) := range f
  have hSeq : Equicontinuous (fun u : S => (u.1 : ℝ → Fin 4 → ℝ)) := by
    intro x V hV
    filter_upwards [heq x V hV] with y hy u
    rcases u.2 with ⟨n, hn⟩
    rw [← hn]
    exact hy n
  have hcompact : IsCompact (closure S) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun u : C(ℝ, Fin 4 → ℝ) => (u : ℝ → Fin 4 → ℝ))
      (𝔖 := 𝒦) (s := S) (fun K hK => hK) hclosed
    · intro K _hK
      exact hSeq.equicontinuousOn K
    · intro K _hK x _hx
      obtain ⟨M, hM⟩ := hbound x
      refine ⟨Metric.closedBall (0 : Fin 4 → ℝ) M, isCompact_closedBall _ _, ?_⟩
      intro u hu
      rcases hu with ⟨n, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hM n
  have hmem : ∀ n, f n ∈ closure S := by
    intro n
    exact subset_closure (show f n ∈ S from mem_range_self n)
  obtain ⟨g, _hg, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hmem
  refine ⟨g, φ, hφ, ?_⟩
  intro T
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv
    (Icc (-T) T) (ConditionallyCompleteLinearOrder.isCompact_Icc _ _)

end GiantVortex.RealCurveCompactness

end
