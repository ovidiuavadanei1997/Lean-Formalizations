module

public import GiantVortex.RadialTrialAdmissible
public import GiantVortex.Frozen.RadialEnergyV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative energy estimates for the manuscript's full admissible trial pair. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialTrial

theorem scalar_gradient_energy_le {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hbound : ∀ x, |deriv (scalar R) x| ≤ D) :
    (∫ x in Ioi (0 : ℝ), x * deriv (scalar R) x ^ 2) ≤ (R + 1) * D ^ 2 := by
  have heq : (∫ x in Ioi (0 : ℝ), x * deriv (scalar R) x ^ 2) =
      ∫ x in Icc R (R + 1), x * deriv (scalar R) x ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hx => hR.trans_le hx.1)
    intro x hx
    by_cases hleft : x < R
    · rw [scalar_deriv_zero_left hleft, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · have hright : R + 1 < x := lt_of_not_ge (fun h => hx.2 ⟨le_of_not_gt hleft, h⟩)
      rw [scalar_deriv_zero_right hright, zero_pow (by decide : 2 ≠ 0), mul_zero]
  rw [heq]
  calc
    (∫ x in Icc R (R + 1), x * deriv (scalar R) x ^ 2) ≤
        ∫ _x in Icc R (R + 1), (R + 1) * D ^ 2 := by
      apply setIntegral_mono_on
        ((scalar_gradient_integrable R).mono_set (fun _ hx => hR.trans_le hx.1))
        continuous_const.integrableOn_Icc measurableSet_Icc
      intro x hx
      have hs : deriv (scalar R) x ^ 2 ≤ D ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hD).mpr (hbound x)
      exact mul_le_mul hx.2 hs (sq_nonneg _) (by linarith only [hR])
    _ = (R + 1) * D ^ 2 := by simp

theorem potential_energy_le {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) :
    (∫ x in Ioi (0 : ℝ), β / 2 * x * (1 - scalar R x ^ 2) ^ 2) ≤ β / 4 * (R + 1) ^ 2 := by
  have hR1 : 0 < R + 1 := by linarith only [hR]
  have heq : (∫ x in Ioi (0 : ℝ), β / 2 * x * (1 - scalar R x ^ 2) ^ 2) =
      ∫ x in Ioc 0 (R + 1), β / 2 * x * (1 - scalar R x ^ 2) ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro x hx
    have hright : R + 1 < x := lt_of_not_ge (fun h => hx.2 ⟨hx.1, h⟩)
    rw [scalar_eq_one hright.le, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  rw [heq]
  calc
    (∫ x in Ioc 0 (R + 1), β / 2 * x * (1 - scalar R x ^ 2) ^ 2) ≤
        ∫ x in Ioc 0 (R + 1), β / 2 * x := by
      apply setIntegral_mono_on ((potential_integrable β R).mono_set Ioc_subset_Ioi_self)
        (((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc
      intro x hx
      have hs : scalar R x ^ 2 ≤ 1 := by
        nlinarith only [(scalar_bounds R x).1, (scalar_bounds R x).2]
      have hp : (1 - scalar R x ^ 2) ^ 2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ (sub_nonneg.mpr hs) zero_le_one).mpr
          (sub_le_self 1 (sq_nonneg _))
      simpa only [mul_one, Pi.mul_apply, id_eq] using mul_le_mul_of_nonneg_left hp
        (mul_nonneg (div_nonneg hβ (by norm_num)) hx.1.le)
    _ = β / 4 * (R + 1) ^ 2 := by
      rw [← intervalIntegral.integral_of_le hR1.le, intervalIntegral.integral_const_mul, integral_id]
      ring

theorem trial_energy_le (n : ℕ) {β R D : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hD : 0 ≤ D)
    (hbound : ∀ x, |deriv (scalar R) x| ≤ D) :
    radialEnergy n β (scalar R, magnetic R) ≤
      (n : ℝ) ^ 2 / R ^ 2 + (R + 1) * D ^ 2 + β / 4 * (R + 1) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hM, hG, hC, hP⟩ := admissible_trial n β hR
  have hzero : (∫ x in Ioi (0 : ℝ), (n : ℝ) ^ 2 / x * magnetic R x ^ 2 * scalar R x ^ 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x _ => coupling_density_zero n hR x)
  unfold radialEnergy
  rw [integral_add ((hM.fun_add hG).fun_add hC) hP, integral_add (hM.fun_add hG) hC,
    integral_add hM hG, magnetic_energy_eq n hR, hzero, add_zero]
  linarith only [scalar_gradient_energy_le hR hD hbound, potential_energy_le hβ hR]

end GiantVortex.RadialTrial
end
