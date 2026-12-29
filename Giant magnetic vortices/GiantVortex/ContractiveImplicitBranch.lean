module

public import GiantVortex.ContractiveLinearInverse
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! A local smooth fixed-point branch, obtained by the manuscript's
identity-minus-derivative inverse rather than assuming parameter regularity. -/

noncomputable section
public section
open Filter
open scoped Topology ContDiff
namespace GiantVortex.NonlinearLeft

theorem exists_contDiffAt_fixedPoint_branch {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : ℝ × E → E}
    (hP : ContDiff ℝ 1 P) {C : ℝ} {z : E} (hfix : P (C,z) = z)
    (hlip : ∀ᶠ u in 𝓝 z, ‖P (C,u)-P (C,z)‖ ≤ (1/3:ℝ)*‖u-z‖) :
    ∃ f : ℝ → E, ContDiffAt ℝ 1 f C ∧ f C = z ∧
      ∀ᶠ t in 𝓝 C, P (t,f t) = f t := by
  let H : ℝ × E → E := fun t => t.2-P t
  have hH : ContDiff ℝ 1 H := contDiff_snd.sub hP
  let A := (fderiv ℝ P (C,z)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : HasFDerivAt (fun u : E => P (C,u)) A z :=
    (hP.differentiable_one (C,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right C z)
  have hA : ‖A‖ ≤ 1/3 := hD.le_of_lip' (by norm_num) hlip
  have hpart : (fderiv ℝ H (C,z)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      ContinuousLinearMap.id ℝ E-A :=
    ((hH.differentiable_one (C,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right C z)).unique
      ((hasFDerivAt_id z).sub hD)
  have hi : ((fderiv ℝ H (C,z)).comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible :=
    hpart.symm ▸ (invertible_id_sub_of_norm_le_third A hA).1
  let f := hH.contDiffAt.implicitFunction (by norm_num : (1:ℕ∞ω) ≠ 0) hi
  refine ⟨f,hH.contDiffAt.contDiffAt_implicitFunction (by norm_num) hi,
    hH.contDiffAt.implicitFunction_apply_self (by norm_num) hi,?_⟩
  filter_upwards [hH.contDiffAt.eventually_apply_implicitFunction (by norm_num) hi] with t ht
  change f t-P (t,f t) = z-P (C,z) at ht
  rw [hfix,sub_self] at ht
  exact (sub_eq_zero.mp ht).symm

end GiantVortex.NonlinearLeft
end
