module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scale radial defect bounds into magnetic value and inward-jet bounds. -/

public section
namespace GiantVortex.RadialCore

theorem scaled_volterra_jet_bounds {n u δ q p : ℝ}
    (hn : 0 ≤ n) (hu : 0 < u)
    (hq : |q| ≤ u ^ 3 * δ ^ 2) (hp : |p| ≤ 2 * u ^ 2 * δ ^ 2) :
    |n / u * q| ≤ n * u ^ 2 * δ ^ 2 ∧
      |n / u ^ 2 * q - n / u * p| ≤ 3 * n * u * δ ^ 2 := by
  constructor
  · rw [abs_mul, abs_div, abs_of_nonneg hn, abs_of_pos hu]
    refine (mul_le_mul_of_nonneg_left hq (div_nonneg hn hu.le)).trans_eq ?_
    field_simp [hu.ne']
  · refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_div, abs_of_nonneg hn, abs_of_nonneg (sq_nonneg u), abs_of_pos hu]
    refine (add_le_add (mul_le_mul_of_nonneg_left hq (div_nonneg hn (sq_nonneg u)))
      (mul_le_mul_of_nonneg_left hp (div_nonneg hn hu.le))).trans_eq ?_
    field_simp [hu.ne']
    ring

end GiantVortex.RadialCore
end
