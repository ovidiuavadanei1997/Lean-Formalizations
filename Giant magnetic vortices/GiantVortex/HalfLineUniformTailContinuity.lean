module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Joint continuity on finite windows and uniform tails give sup-norm continuity. -/

public section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace GiantVortex

theorem continuous_bcf_of_joint_and_uniform_tails {A : Type*} [TopologicalSpace A] {K : ℝ}
    (F : A → Ici K →ᵇ ℝ)
    (hj : Continuous (fun t : A × Ici K => F t.1 t.2))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ,
      ∀ a (x : Ici K), T ≤ (x:ℝ) → |F a x| < ε) : Continuous F := by
  have hcm : Continuous (fun a => (F a).toContinuousMap) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hj
  apply continuous_iff_continuousAt.mpr
  intro a
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨T,hT⟩ := htail (ε/3) (by linarith only [hε])
  let l : Ici K := ⟨K,le_rfl⟩
  let u : Ici K := ⟨max K T,le_max_left _ _⟩
  have hcompact : IsCompact (Icc l u) := by
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc : IsCompact (Icc K (max K T)))
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hcm.continuousAt (x := a)) (Icc l u) hcompact
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with b hb
  intro x
  by_cases hx : (x:ℝ) ≤ max K T
  · exact hb x ⟨x.property,hx⟩
  · have hfar : T ≤ (x:ℝ) := (le_max_right _ _).trans (le_of_lt (lt_of_not_ge hx))
    have hdist := dist_le_norm_add_norm (F a x) (F b x)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hdist
    exact hdist.trans_lt (by linarith only [hT a x hfar,hT b x hfar,hε])

end GiantVortex
end
