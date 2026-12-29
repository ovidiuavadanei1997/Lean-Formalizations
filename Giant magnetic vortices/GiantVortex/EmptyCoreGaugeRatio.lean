module

public import GiantVortex.EmptyCorePotentialAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A factorized form of the manuscript's two-region gauge derivative bound. -/

public section
namespace GiantVortex.EmptyCore

theorem gauge_derivative_scaled_le (N : ℝ) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    (N / u ^ 2 + N / R ^ 2) * (N / R ^ 2) * (R - u) ^ 2 ≤
      (N / u - N * u / R ^ 2) ^ 2 := by
  have heq : (N / u - N * u / R ^ 2) ^ 2 -
      (N / u ^ 2 + N / R ^ 2) * (N / R ^ 2) * (R - u) ^ 2 =
      2 * N ^ 2 * (R - u) ^ 2 / (u * R ^ 3) := by
    field_simp [hR.ne', hu.ne']
    ring
  have hnonneg : 0 ≤ 2 * N ^ 2 * (R - u) ^ 2 / (u * R ^ 3) := by positivity
  linarith only [heq, hnonneg]

theorem gauge_derivative_scaled_le_of_slope {N R u m : ℝ}
    (hN : 0 ≤ N) (hR : 0 < R) (hu : 0 < u) (hslope : m ≤ N / R ^ 2) :
    (N / u ^ 2 + N / R ^ 2) * m * (R - u) ^ 2 ≤
      (N / u - N * u / R ^ 2) ^ 2 := by
  apply le_trans _ (gauge_derivative_scaled_le N hR hu)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hslope (by positivity)) (sq_nonneg _)

theorem symbol_derivative_scaled_le {Γ Γp π Vp m η : ℝ}
    (hΓp : 0 ≤ Γp) (hπ : 0 < π) (hm : 0 < m)
    (hΓsq : Γ ^ 2 ≤ 2 * π ^ 2) (hscaled : Γp * m * η ^ 2 ≤ Γ ^ 2)
    (hVp : Vp ≤ 2 * Γ * Γp) :
    Vp * m * η ^ 2 ≤ 8 * π ^ 3 := by
  have hlinear : Γ ≤ 2 * π := by nlinarith only [hΓsq, hπ, sq_nonneg (Γ - 2 * π)]
  have h1 := mul_le_mul_of_nonneg_right hVp (mul_nonneg hm.le (sq_nonneg η))
  have h2 := mul_le_mul_of_nonneg_right hlinear
    (mul_nonneg (mul_nonneg hΓp hm.le) (sq_nonneg η))
  have h3 := mul_le_mul_of_nonneg_left (hscaled.trans hΓsq) hπ.le
  nlinarith only [h1, h2, h3]

theorem potential_derivative_pos {Γ Γp u : ℝ} (hu : 0 < u)
    (hΓu : 1 ≤ Γ * u) (hΓp : 1 ≤ Γp * u ^ 2) :
    0 < 2 * Γ * Γp - 1 / (2 * u ^ 3) := by
  have hprod := mul_le_mul hΓu hΓp zero_le_one (zero_le_one.trans hΓu)
  apply sub_pos.mpr
  apply (div_lt_iff₀ (mul_pos (by norm_num) (pow_pos hu 3))).mpr
  nlinarith only [hprod]

theorem symbol_derivative_ratio_le {Γ Γp π Vp m η : ℝ}
    (hΓp : 0 ≤ Γp) (hπ : 0 < π) (hm : 0 < m) (hη : 1 ≤ η)
    (hΓsq : Γ ^ 2 ≤ 2 * π ^ 2) (hscaled : Γp * m * η ^ 2 ≤ Γ ^ 2)
    (hVp : Vp ≤ 2 * Γ * Γp) :
    (Vp / (2 * π)) / π ^ 2 ≤ (16 / m) / (1 + η) ^ 2 := by
  have hs := symbol_derivative_scaled_le hΓp hπ hm hΓsq hscaled hVp
  have hηpos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have hr : (Vp / (2 * π)) / π ^ 2 ≤ 4 / (m * η ^ 2) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hπ) (mul_pos hm (sq_pos_of_pos hηpos))).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos (by norm_num) hπ)).mpr
    nlinarith only [hs]
  apply hr.trans
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos hm (sq_pos_of_pos hηpos))
    (mul_pos hm (sq_pos_of_pos (by linarith : 0 < 1 + η)))).mpr
  have hsq : (1 + η) ^ 2 ≤ 4 * η ^ 2 := by nlinarith only [hη, sq_nonneg (η - 1)]
  nlinarith only [mul_le_mul_of_nonneg_left hsq hm.le]

end GiantVortex.EmptyCore
end
