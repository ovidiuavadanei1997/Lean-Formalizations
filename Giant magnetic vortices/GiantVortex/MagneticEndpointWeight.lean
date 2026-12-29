module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The magnetic value and inward jet share the endpoint polynomial loss. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_endpoint_weighted_bound {n R t δ w H Hp : ℝ}
    (hscale : n ≤ 2 * R ^ 2) (hR : 1 ≤ R)
    (ht : 0 ≤ t) (htR : t ≤ R) (hw : w ≤ 1)
    (hH : |H| ≤ n * t ^ 2 * δ ^ 2) (hHp : |Hp| ≤ 3 * n * t * δ ^ 2) :
    |H| + w * |Hp| ≤ 8 * R ^ 9 * δ ^ 2 := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hval := mul_le_mul hscale (pow_le_pow_left₀ ht htR 2) (sq_nonneg t)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg R))
  have hjet := mul_le_mul hscale htR ht
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg R))
  have hv : n * t ^ 2 ≤ 2 * R ^ 9 := by
    nlinarith only [hval, pow_le_pow_right₀ hR (by norm_num : 4 ≤ 9)]
  have hp : 3 * n * t ≤ 6 * R ^ 9 := by
    nlinarith only [hjet, pow_le_pow_right₀ hR (by norm_num : 3 ≤ 9)]
  linarith only [hH.trans (mul_le_mul_of_nonneg_right hv (sq_nonneg δ)),
    hHp.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg δ)),
    mul_le_mul_of_nonneg_right hw (abs_nonneg Hp)]

end GiantVortex.RadialCore
end
