module

public import GiantVortex.RadialTrialMagneticEnergy
public import GiantVortex.RadialTrialScalarDerivative
public import GiantVortex.PositiveRayCompactReplacement
public import GiantVortex.Frozen.RadialAdmissibleV1
import Mathlib.Tactic.Ring

/-! Full admissibility, including all four energy integrals, of the paper's trial pair. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialTrial

theorem integrable_positive_of_continuous_vanish_above {f : ℝ → ℝ} {M : ℝ}
    (hc : Continuous f) (hz : ∀ x, M < x → f x = 0) : IntegrableOn f (Ioi 0) := by
  apply RadialVariation.integrableOn_of_eqOn_outside (a := 0) (b := M)
    (f := fun _ => 0) integrableOn_zero hc.integrableOn_Icc
  intro x hx
  exact (hz x (lt_of_not_ge (fun hm => hx.2 ⟨hx.1.le, hm⟩))).symm

theorem scalar_gradient_integrable (R : ℝ) :
    IntegrableOn (fun x => x * deriv (scalar R) x ^ 2) (Ioi 0) := by
  apply integrable_positive_of_continuous_vanish_above (M := R + 1)
    (continuous_id.mul (((scalar_contDiff R).continuous_deriv (by simp)).pow 2))
  intro x hx
  change x * deriv (scalar R) x ^ 2 = 0
  rw [scalar_deriv_zero_right hx, zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem potential_integrable (β R : ℝ) :
    IntegrableOn (fun x => β / 2 * x * (1 - scalar R x ^ 2) ^ 2) (Ioi 0) := by
  apply integrable_positive_of_continuous_vanish_above (M := R + 1)
    ((continuous_const.mul continuous_id).mul
      ((continuous_const.sub ((scalar_contDiff R).continuous.pow 2)).pow 2))
  intro x hx
  change β / 2 * x * (1 - scalar R x ^ 2) ^ 2 = 0
  rw [scalar_eq_one hx.le, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem coupling_density_zero (n : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    (n : ℝ) ^ 2 / x * magnetic R x ^ 2 * scalar R x ^ 2 = 0 := by
  calc
    (n : ℝ) ^ 2 / x * magnetic R x ^ 2 * scalar R x ^ 2 =
        (n : ℝ) ^ 2 / x * (magnetic R x * scalar R x) ^ 2 := by ring
    _ = 0 := by rw [coupling_zero hR, zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem admissible_trial (n : ℕ) (β : ℝ) {R : ℝ} (hR : 0 < R) :
    RadialAdmissible n β (scalar R, magnetic R) := by
  obtain ⟨hφ0, ha0, hφInf, haInf⟩ := trial_traces hR
  refine ⟨(scalar_contDiff R).continuous.continuousOn, (magnetic_continuous R).continuousOn,
    (fun A B hA hAB => trial_local_h1 hR hA hAB),
    (fun x _ => ⟨(scalar_bounds R x).1, (magnetic_bounds R x).1⟩),
    hφ0, ha0, hφInf, haInf, magnetic_density_integrable n hR, scalar_gradient_integrable R,
    ?_, potential_integrable β R⟩
  exact integrableOn_zero.congr_fun (fun x _ => (coupling_density_zero n hR x).symm) measurableSet_Ioi

end GiantVortex.RadialTrial
end
