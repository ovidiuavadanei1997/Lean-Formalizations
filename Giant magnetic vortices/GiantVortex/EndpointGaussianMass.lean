module

public import GiantVortex.GaussianIntervalMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform Gaussian mass bound for the endpoint Wronskian integral. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem endpoint_gaussian_mass_le {a T R : ℝ}
    (ha : 0 < a) (hT : 1 ≤ T) (hTR : T ≤ R) :
    (∫ s in T..R, Real.exp (-a * (s ^ 2 - T ^ 2))) ≤ 1 / a := by
  have hm := GaussianInterval.polynomial_gaussian_tail_moment
    (c := a) (p := -1) (K := T) (η := T) (T := R) ha hT
    (by nlinarith only [mul_nonneg ha.le (sq_nonneg T)] : -1 ≤ a * T ^ 2) le_rfl hTR
  simp only [neg_add_cancel, Real.rpow_zero, one_mul, Real.rpow_neg_one] at hm
  have hinv : (1 + T)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 2) (by linarith only [hT] : 2 ≤ 1 + T)
  exact hm.trans ((mul_le_mul_of_nonneg_left hinv (div_nonneg (by norm_num) ha.le)).trans_eq
    (by ring))

theorem radial_endpoint_gaussian_mass_le {a R t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hT : 1 ≤ R - t) :
    (∫ s in (0 : ℝ)..t, Real.exp (-a * ((R - s) ^ 2 - (R - t) ^ 2))) ≤ 1 / a := by
  rw [intervalIntegral.integral_comp_sub_left
    (fun s : ℝ => Real.exp (-a * (s ^ (2 : ℕ) - (R - t) ^ (2 : ℕ)))) R, sub_zero]
  exact endpoint_gaussian_mass_le ha hT (sub_le_self R ht)

end GiantVortex.RadialCore
end
