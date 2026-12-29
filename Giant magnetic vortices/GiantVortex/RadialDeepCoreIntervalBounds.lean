module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometry and Gaussian comparisons on the deep-core Langer interval. -/

public section
namespace GiantVortex.RadialCore

theorem half_radius_le_of_langer_interval {n u r : ℝ}
    (hn : 2 ≤ n) (hu : 0 ≤ u) (hr : u - u / n ≤ r) :
    u / 2 ≤ r := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hdiv : u / n ≤ u / 2 := (div_le_iff₀ hn0).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hn hu])
  linarith only [hdiv, hr]

theorem scaled_gauge_abs_le_of_half_radius {n u r a : ℝ}
    (hn : 0 ≤ n) (hu : 0 < u) (hr : u / 2 ≤ r)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |n / r * a| ≤ 2 * (n / u) := by
  have hr0 : 0 < r := (half_pos hu).trans_le hr
  rw [abs_of_nonneg (mul_nonneg (div_nonneg hn hr0.le) ha0)]
  have hcap : n / r * a ≤ n / r := mul_le_of_le_one_right (div_nonneg hn hr0.le) ha1
  apply hcap.trans
  apply (div_le_iff₀ hr0).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (le_div_iff₀ hu).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hr hn]

theorem gaussian_le_on_quarter_core {R r c : ℝ}
    (hR : 0 ≤ R) (hr : r ≤ 3 * R / 4) (hc : 0 ≤ c) :
    Real.exp (-c * (R - r) ^ 2) ≤ Real.exp (-c * R ^ 2 / 16) := by
  have hdist : R / 4 ≤ R - r := by linarith only [hr]
  have hsquare : (R / 4) ^ 2 ≤ (R - r) ^ 2 := (sq_le_sq₀ (by positivity) (by linarith only [hR, hdist])).mpr hdist
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hsquare hc]

end GiantVortex.RadialCore
end
