module

public import GiantVortex.SmoothContractiveBallFixedPoints

/-! The two-coefficient right chart needs second order dependence.
Generalize the local implicit-branch argument to a Banach parameter space
and patch by uniqueness on the original closed ball. -/

noncomputable section
public section
open Set Filter GiantVortex.NonlinearLeft
open scoped Topology ContDiff
namespace GiantVortex.RightTail

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_contDiffAt_two_branch {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : F × E → E}
    (hP : ContDiff ℝ 2 P) {C : F} {z : E} (hfix : P (C,z) = z)
    (hlip : ∀ᶠ u in 𝓝 z, ‖P (C,u)-P (C,z)‖ ≤ (1/3:ℝ)*‖u-z‖) :
    ∃ f : F → E, ContDiffAt ℝ 2 f C ∧ f C = z ∧
      ∀ᶠ t in 𝓝 C, P (t,f t) = f t := by
  let H : F × E → E := fun t => t.2-P t
  have hH : ContDiff ℝ 2 H := contDiff_snd.sub hP
  let A := (fderiv ℝ P (C,z)).comp (ContinuousLinearMap.inr ℝ F E)
  have hD : HasFDerivAt (fun u : E => P (C,u)) A z :=
    (hP.differentiable (by norm_num) (C,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right C z)
  have hA : ‖A‖ ≤ 1/3 := hD.le_of_lip' (by norm_num) hlip
  have hpart : (fderiv ℝ H (C,z)).comp (ContinuousLinearMap.inr ℝ F E) =
      ContinuousLinearMap.id ℝ E-A :=
    ((hH.differentiable (by norm_num) (C,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right C z)).unique
      ((hasFDerivAt_id z).sub hD)
  have hi : ((fderiv ℝ H (C,z)).comp (ContinuousLinearMap.inr ℝ F E)).IsInvertible :=
    hpart.symm ▸ (invertible_id_sub_of_norm_le_third A hA).1
  let f := hH.contDiffAt.implicitFunction (by norm_num : (2:ℕ∞ω) ≠ 0) hi
  refine ⟨f,hH.contDiffAt.contDiffAt_implicitFunction (by norm_num) hi,
    hH.contDiffAt.implicitFunction_apply_self (by norm_num) hi,?_⟩
  filter_upwards [hH.contDiffAt.eventually_apply_implicitFunction (by norm_num) hi] with t ht
  change f t-P (t,f t) = z-P (C,z) at ht
  rw [hfix,sub_self] at ht
  exact (sub_eq_zero.mp ht).symm

theorem contDiffOn_two_fixedPoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : F × E → E} (hP : ContDiff ℝ 2 P)
    {s : Set F} {r : ℝ} {Z : F → E}
    (hZ : ∀ C ∈ s, ‖Z C‖ < r ∧ P (C,Z C) = Z C)
    (hlip : ∀ C ∈ s, ∀ z u : E, ‖z‖ ≤ r → ‖u‖ ≤ r →
      ‖P (C,z)-P (C,u)‖ ≤ (1/3:ℝ)*‖z-u‖) :
    ContDiffOn ℝ 2 Z s := by
  intro C hC
  have hball : {u : E | ‖u‖ < r} ∈ 𝓝 (Z C) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (hZ C hC).1
  have hl : ∀ᶠ u in 𝓝 (Z C), ‖P (C,u)-P (C,Z C)‖ ≤ (1/3:ℝ)*‖u-Z C‖ := by
    filter_upwards [hball] with u hu
    exact hlip C hC u (Z C) hu.le (hZ C hC).1.le
  obtain ⟨f,hf,hfC,hfixed⟩ := exists_contDiffAt_two_branch hP (hZ C hC).2 hl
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

theorem exists_contDiffOn_two_ball_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : F × E → E} (hP : ContDiff ℝ 2 P)
    {s : Set F} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ C ∈ s, ‖P (C,0)‖ ≤ r/3)
    (hlip : ∀ C ∈ s, ∀ z u : E, ‖z‖ ≤ r → ‖u‖ ≤ r →
      ‖P (C,z)-P (C,u)‖ ≤ (1/3:ℝ)*‖z-u‖) :
    ∃ Z : F → E, ContDiffOn ℝ 2 Z s ∧ ∀ C ∈ s,
      ‖Z C‖ ≤ r/2 ∧ P (C,Z C) = Z C ∧
      ∀ u : E, ‖u‖ ≤ r → P (C,u) = u → u = Z C := by
  have hex : ∀ C : F, ∃ z : E, C ∈ s →
      ‖z‖ ≤ r/2 ∧ P (C,z) = z ∧ ∀ u : E, ‖u‖ ≤ r → P (C,u) = u → u = z := by
    intro C
    by_cases hC : C ∈ s
    · obtain ⟨z,hz⟩ := exists_interior_fixedPoint_of_third_bounds hr (fun z => P (C,z))
        (hzero C hC) (hlip C hC)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => False.elim (hC h)⟩
  choose Z hZ using hex
  exact ⟨Z,contDiffOn_two_fixedPoints hP
    (fun C hC => ⟨(hZ C hC).1.trans_lt (by linarith only [hr]),(hZ C hC).2.1⟩) hlip,hZ⟩

end GiantVortex.RightTail
end
