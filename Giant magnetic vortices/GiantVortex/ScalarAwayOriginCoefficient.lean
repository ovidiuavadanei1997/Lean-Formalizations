module

public import GiantVortex.RadialScalarCoefficientBounds
import Mathlib.Tactic.Linarith

/-! Polynomial coefficient control for the scalar equation at physical radii at least one. -/

public section
namespace GiantVortex.RadialOrigin

theorem scalar_coefficient_abs_le_away_origin {N β r a φ : ℝ}
    (hr : 1 ≤ r) (hβ : 0 ≤ β) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    |(N / r) ^ 2 * a ^ 2 + β * (φ ^ 2 - 1)| ≤ N ^ 2 + β := by
  have hc : |(N / r) ^ 2 * a ^ 2 + β * (φ ^ 2 - 1)| ≤ (N / r) ^ 2 + β := by
    simpa only [one_pow, mul_one] using
      scalar_radial_coefficient_abs_le (n := N / r) hβ zero_le_one le_rfl ha ha1 hφ hφ1
  have hdiv : (N / r) ^ 2 ≤ N ^ 2 := by
    simpa only [div_pow] using div_le_self (sq_nonneg N)
      (show 1 ≤ r ^ 2 by nlinarith only [hr, sq_nonneg (r - 1)])
  exact hc.trans (add_le_add hdiv le_rfl)

theorem second_jet_abs_le_of_radial_equation {r f v z P K : ℝ}
    (hr : 1 ≤ r) (hf : 0 ≤ f) (heq : z + v / r = P * f) (hP : |P| ≤ K) :
    |z| ≤ |v| + K * f := by
  have hz : z = P * f - v / r := eq_sub_iff_add_eq.mpr heq
  have hd : |v / r| ≤ |v| := by
    simpa only [abs_div, abs_of_pos (zero_lt_one.trans_le hr)] using div_le_self (abs_nonneg v) hr
  have ht : |z| ≤ |P| * f + |v / r| := by
    simpa only [hz, abs_mul, abs_of_nonneg hf] using abs_sub (P * f) (v / r)
  exact ht.trans (by
    simpa only [add_comm] using add_le_add (mul_le_mul_of_nonneg_right hP hf) hd)

end GiantVortex.RadialOrigin
end
