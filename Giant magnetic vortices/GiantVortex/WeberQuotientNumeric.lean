module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical normalized-derivative control for the small growing-mode ratio. -/

public section
namespace GiantVortex.CoreWKB

/-- Two logarithmic-slope bounds control the derivative of the growing ratio
by its relative value, with the same symbol normalization. -/
theorem quotient_derivative_bound {p d g dp gp A B : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hg : 0 ≤ g)
    (hdp : |dp| ≤ 4 * p * d) (hgp : |gp| ≤ 4 * p * g) :
    |(B / A) * ((gp * d - g * dp) / d ^ 2)| / p ≤
      8 * (|B| * g / (|A| * d)) := by
  have hnum : |gp * d - g * dp| ≤ 8 * p * g * d := calc
    _ ≤ |gp| * d + g * |dp| := by
      simpa only [abs_mul, abs_of_pos hd, abs_of_nonneg hg] using abs_sub (gp * d) (g * dp)
    _ ≤ (4 * p * g) * d + g * (4 * p * d) := by gcongr
    _ = _ := by ring
  have hfrac : |gp * d - g * dp| / (d ^ 2 * p) ≤ 8 * g / d := calc
    _ ≤ (8 * p * g * d) / (d ^ 2 * p) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp
  calc
    _ = (|B| / |A|) * (|gp * d - g * dp| / (d ^ 2 * p)) := by
      rw [abs_mul, abs_div, abs_div, abs_of_nonneg (sq_nonneg d)]
      ring
    _ ≤ (|B| / |A|) * (8 * g / d) :=
      mul_le_mul_of_nonneg_left hfrac (div_nonneg (abs_nonneg B) (abs_nonneg A))
    _ = _ := by ring

end GiantVortex.CoreWKB
end
