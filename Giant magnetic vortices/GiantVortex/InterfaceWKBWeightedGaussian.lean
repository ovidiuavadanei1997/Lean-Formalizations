module

public import GiantVortex.RadialFiniteWeberGaussian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Quadratic weights absorbed by the actual Gaussian scalar bound. -/

public section
namespace GiantVortex.InterfaceWKB

theorem gaussian_square_weighted_bound {c C η Φ : ℝ} (hc : 0 < c)
    (hη : 1 ≤ η) (hΦ : |Φ| ≤ C * Real.exp (-c * η ^ 2)) :
    η ^ 2 * Φ ^ 2 ≤ C ^ 2 * (Real.exp c * 2 / c ^ 2) := by
  exact
    let e := Real.exp (-c * η ^ 2)
    let A := Real.exp c * 2 / c ^ 2
    let hb := RadialFiniteWeber.quadratic_gaussian_bounds hc hη
    let hs : Φ ^ 2 ≤ (C * e) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Φ) hΦ 2
    calc
      η ^ 2 * Φ ^ 2 ≤ η ^ 2 * (C * e) ^ 2 := mul_le_mul_of_nonneg_left hs (sq_nonneg η)
      _ = (η ^ 2 * e) * e * C ^ 2 := by ring
      _ ≤ A * 1 * C ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hb.2.1 hb.1 (Real.exp_pos _).le
            (le_trans (mul_nonneg (sq_nonneg η) (Real.exp_pos _).le) hb.2.1)) (sq_nonneg C)
      _ = C ^ 2 * A := by ring

end GiantVortex.InterfaceWKB
end
