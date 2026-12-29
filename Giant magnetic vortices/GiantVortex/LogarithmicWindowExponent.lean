module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cutoff chosen before K makes the distant Gaussian endpoint negligible. -/

public section
namespace GiantVortex

theorem logarithmic_window_exponent_lower {c A R : ℝ}
    (hc : 0 < c) (hA : 1 + 1 / c ≤ A) (hR : 1 ≤ R) :
    Real.log R ≤ c * (A * Real.sqrt (Real.log R)) ^ 2 := by
  have hi : 0 < 1 / c := one_div_pos.mpr hc
  have hA1 : 1 ≤ A := by linarith only [hA, hi]
  have hmul := mul_le_mul_of_nonneg_left hA hc.le
  have hid : c * (1 + 1 / c) = c + 1 := by field_simp
  rw [hid] at hmul
  have hcA : 1 ≤ c * A := by linarith only [hmul, hc]
  have hs := mul_le_mul hcA hA1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ c * A)
  have hlog := Real.log_nonneg hR
  have hh := mul_le_mul_of_nonneg_right hs hlog
  rw [mul_pow, Real.sq_sqrt hlog]
  nlinarith only [hh]

end GiantVortex
end
