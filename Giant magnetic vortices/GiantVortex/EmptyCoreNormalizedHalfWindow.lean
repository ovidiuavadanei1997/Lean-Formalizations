module

public import GiantVortex.EmptyCoreNormalizedBounds
public import GiantVortex.EmptyCoreHalfWindowPotential
public import GiantVortex.ScalarSlopeUpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit first-jet bounds for the normalized regular branch below half the radius. -/

public section
open Set
namespace GiantVortex.EmptyCore
open RadialFrobenius

theorem normalized_half_window_jet_bound (n : ℕ) (hn : 1 ≤ n) {β R K m : ℝ}
    (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4) (hm : 0 < m) (hK : 4 ≤ K)
    (hmK : 4 ≤ m * K) (hKR : K < R) (hslope : m ≤ (n : ℝ) / R ^ 2)
    (hupper : (n : ℝ) / R ^ 2 ≤ 2) (x : Ico K R) (hx : (x : ℝ) ≤ R / 2) :
    let a := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4
    let b := (n : ℝ) ^ 2 / (4 * R ^ 4)
    |normalizedJetMap n a b K R x| ≤
      ((1 + 16 / m) * 32) * (1 + (x : ℝ)) * normalizedValueMap n a b K R x := by
  have hb := normalized_log_bounds n hn hβ4 hm hK hmK hKR hslope x
  exact
    let V := ((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - x) ^ 2)
    let w := 1 + (x : ℝ)
    have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 4).trans hK
    have hw : 1 ≤ w := le_add_of_nonneg_right (hK0.trans x.property.1)
    have hwp : 0 < w := zero_lt_one.trans_le hw
    have hR : 2 ≤ R := ((by norm_num : (2 : ℝ) ≤ 4).trans hK).trans hKR.le
    have hV : V ≤ 1024 * w ^ 2 := half_window_potential_upper
      (Nat.cast_nonneg n) hR hβ0 (hK0.trans x.property.1) hx hupper
    have herr : |(-normalizedJetMap n _ _ K R x /
        normalizedValueMap n _ _ K R x) - Real.sqrt V| ≤
        (16 / m) * Real.sqrt V / w :=
      (abs_of_nonneg hb.2.2.1).le.trans
        (hb.2.2.2.trans ((show (16 / m / w ^ 2) * Real.sqrt V =
          (16 / m) * Real.sqrt V / w ^ 2 from by ring).trans_le
          (div_le_div_of_nonneg_left
            (mul_nonneg (div_nonneg (by norm_num) hm.le) (Real.sqrt_nonneg V)) hwp
            (by nlinarith only [hw] : w ≤ w ^ 2))))
    have hlin := scalar_slope_linear_upper hw
      (div_nonneg (by norm_num) hm.le) (by norm_num : (0 : ℝ) ≤ 1024) hV herr
    (div_le_iff₀ hb.1).mp (by
      simpa only [abs_div, abs_neg, abs_of_pos hb.1,
        show Real.sqrt (1024 : ℝ) = 32 from
          (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)] using hlin)

end GiantVortex.EmptyCore
end
