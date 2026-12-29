module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Langer coefficient estimate on intervals reaching radius one half. -/

public section
namespace GiantVortex.RadialCore

theorem langer_coefficient_abs_le_of_half_radius {γ β φ r t G B : ℝ}
    (hr : (1 : ℝ) / 2 ≤ r) (ht : 1 ≤ t)
    (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hG : 0 ≤ G) (hγ : |γ| ≤ G * t) :
    |γ ^ 2 + β * (φ ^ 2 - 1) - 1 / (4 * r ^ 2)| ≤
      (G ^ 2 + B + 1) * t ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hr
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht, sq_nonneg (t - 1)]
  have hφsq : φ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hφ0 hφ1 2
  have hβterm : |β * (φ ^ 2 - 1)| ≤ B := by
    simpa only [abs_mul, abs_of_nonneg hβ0, abs_of_nonpos (sub_nonpos.mpr hφsq), neg_sub] using
      (show β * (1 - φ ^ 2) ≤ B by nlinarith only [hβB, mul_nonneg hβ0 (sq_nonneg φ)])
  have hrecip0 : 0 < 1 / (4 * r ^ 2) := by positivity
  have hden : 1 ≤ 4 * r ^ 2 := by nlinarith only [hr, sq_nonneg (r - 1 / 2)]
  have hrecip : 1 / (4 * r ^ 2) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4 * r ^ 2)).mpr
    (by simpa only [one_mul] using hden)
  have hγsq : γ ^ 2 ≤ G ^ 2 * t ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg γ) (mul_nonneg hG ht0)).mpr hγ
  have hsum := abs_sub (γ ^ 2 + β * (φ ^ 2 - 1)) (1 / (4 * r ^ 2))
  have hadd := abs_add_le (γ ^ 2) (β * (φ ^ 2 - 1))
  rw [abs_of_nonneg (sq_nonneg γ)] at hadd
  rw [abs_of_pos hrecip0] at hsum
  have hcoeff : |γ ^ 2 + β * (φ ^ 2 - 1) - 1 / (4 * r ^ 2)| ≤ γ ^ 2 + B + 1 := by
    linarith only [hsum, hadd, hβterm, hrecip]
  have hBscale := mul_le_mul_of_nonneg_left ht2
    (show 0 ≤ B + 1 by linarith only [hβ0, hβB])
  nlinarith only [hcoeff, hγsq, hBscale]

end GiantVortex.RadialCore
end
