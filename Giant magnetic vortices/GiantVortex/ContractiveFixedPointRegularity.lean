module

public import GiantVortex.ContractiveImplicitBranch

/-! Local implicit branches agree with the original-ball fixed points by
contraction uniqueness, including at endpoints of the parameter set. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem contDiffOn_fixedPoints_of_ball_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : ℝ × E → E} (hP : ContDiff ℝ 1 P)
    {s : Set ℝ} {r : ℝ} {Z : ℝ → E}
    (hZ : ∀ C ∈ s, ‖Z C‖ < r ∧ P (C,Z C) = Z C)
    (hlip : ∀ C ∈ s, ∀ z u : E, ‖z‖ ≤ r → ‖u‖ ≤ r →
      ‖P (C,z)-P (C,u)‖ ≤ (1/3:ℝ)*‖z-u‖) :
    ContDiffOn ℝ 1 Z s := by
  intro C hC
  have hball : {u : E | ‖u‖ < r} ∈ 𝓝 (Z C) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (hZ C hC).1
  have hl : ∀ᶠ u in 𝓝 (Z C), ‖P (C,u)-P (C,Z C)‖ ≤ (1/3:ℝ)*‖u-Z C‖ := by
    filter_upwards [hball] with u hu
    exact hlip C hC u (Z C) hu.le (hZ C hC).1.le
  obtain ⟨f,hf,hfC,hfixed⟩ := exists_contDiffAt_fixedPoint_branch hP (hZ C hC).2 hl
  have hfnorm : ∀ᶠ t in 𝓝 C, ‖f t‖ < r := by
    change f ⁻¹' {u : E | ‖u‖ < r} ∈ 𝓝 C
    apply hf.continuousAt.preimage_mem_nhds
    rw [hfC]
    exact hball
  have heq : Z =ᶠ[𝓝[s] C] f := by
    filter_upwards [hfixed.filter_mono nhdsWithin_le_nhds,
      hfnorm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hft hfn ht
    have h := hlip t ht (Z t) (f t) (hZ t ht).1.le hfn.le
    rw [(hZ t ht).2,hft] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [h,norm_nonneg (Z t-f t)]))
  exact hf.contDiffWithinAt.congr_of_eventuallyEq heq hfC.symm

end GiantVortex.NonlinearLeft
end
