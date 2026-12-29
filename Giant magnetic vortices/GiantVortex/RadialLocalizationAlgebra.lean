module

public import GiantVortex.RadialLeadingRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact normalized energy defect and the two relative-error comparisons. -/

public section
namespace GiantVortex.RadialLocalization

theorem quadratic_energy_defect {n s R₀ x : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hx : 0 < x) (hR₀ : R₀ ^ 2 = 2 * n / s) :
    n ^ 2 / (x * R₀) ^ 2 + s ^ 2 / 4 * (x * R₀) ^ 2 - s * n =
      s * n / 2 * (x - x⁻¹) ^ 2 := by
  rw [mul_pow, hR₀]
  field_simp
  ring

theorem energy_defect {n β R R₀ : ℝ} (hn : 0 < n) (hβ : 0 < β)
    (hR : 0 < R) (hR₀ : 0 < R₀) (hsq : R₀ ^ 2 = 2 * n / Real.sqrt β) :
    n ^ 2 / R ^ 2 + β / 4 * R ^ 2 - Real.sqrt β * n =
      Real.sqrt β * n / 2 * (R / R₀ - (R / R₀)⁻¹) ^ 2 := by
  have h := quadratic_energy_defect hn (Real.sqrt_pos.mpr hβ) (div_pos hR hR₀) hsq
  rw [div_mul_cancel₀ R hR₀.ne', Real.sq_sqrt hβ.le] at h
  exact h

theorem magnetic_coefficient_ratio {n β R R₀ : ℝ} (hn : 0 < n) (hβ : 0 < β)
    (hR : 0 < R) (hR₀ : 0 < R₀) (hsq : R₀ ^ 2 = 2 * n / Real.sqrt β) :
    2 * n / R ^ 2 = Real.sqrt β * (R / R₀)⁻¹ ^ 2 := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hx : 0 < R / R₀ := div_pos hR hR₀
  calc
    2 * n / R ^ 2 = 2 * n / ((R / R₀) * R₀) ^ 2 := by rw [div_mul_cancel₀ R hR₀.ne']
    _ = Real.sqrt β * (R / R₀)⁻¹ ^ 2 := by
      rw [mul_pow, hsq]
      field_simp

theorem relative_error_le_defect {x : ℝ} (hx : 0 < x) :
    |x - 1| ≤ |x - x⁻¹| := by
  have hi : 0 < x⁻¹ := inv_pos.mpr hx
  have heq : x - x⁻¹ = (x - 1) * (1 + x⁻¹) := by field_simp; ring
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 + x⁻¹)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hi])

/-- Generic inverse-square comparison, adapted from
`PrivateGaussianLiteralDominant.inverse_square_relative_bound` without importing its profile module. -/
theorem inverse_square_relative_bound {z : ℝ} (hz : |z - 1| ≤ 1 / 2) :
    |z⁻¹ ^ 2 - 1| ≤ 10 * |z - 1| := by
  have hzlo : 1 / 2 ≤ z := by linarith only [(abs_le.mp hz).1]
  have hzhi : z ≤ 3 / 2 := by linarith only [(abs_le.mp hz).2]
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num) hzlo
  have hsqpos : 0 < z ^ 2 := sq_pos_of_pos hzpos
  have hsq : 1 / 4 ≤ z ^ 2 := by nlinarith only [hzlo]
  have hplus : |z + 1| ≤ 5 / 2 := by
    rw [abs_of_pos (by linarith only [hzlo] : 0 < z + 1)]
    linarith only [hzhi]
  have hid : |z⁻¹ ^ 2 - 1| = |z - 1| * |z + 1| / z ^ 2 := by
    rw [← abs_mul, ← abs_of_pos hsqpos, ← abs_div]
    have heq : z⁻¹ ^ 2 - 1 = -((z - 1) * (z + 1) / z ^ 2) := by
      field_simp
      ring
    rw [heq, abs_neg]
  rw [hid]
  apply (div_le_iff₀ hsqpos).2
  have hn := mul_le_mul_of_nonneg_left hplus (abs_nonneg (z - 1))
  have hd := mul_le_mul_of_nonneg_left hsq (abs_nonneg (z - 1))
  nlinarith only [hn, hd]

end GiantVortex.RadialLocalization
end
