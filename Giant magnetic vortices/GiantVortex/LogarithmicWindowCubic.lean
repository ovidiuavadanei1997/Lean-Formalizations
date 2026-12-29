module

public import GiantVortex.LogarithmicWindowGeometry
import Mathlib.Tactic.Ring

/-! Polynomial logarithmic windows are small compared with the radius. -/

public section
open Filter
namespace GiantVortex

theorem sqrt_log_pow_div_tendsto_zero (k : ℕ) :
    Tendsto (fun R : ℝ => (Real.sqrt (Real.log R)) ^ k / R) atTop (nhds 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((k : ℝ) / 2)
    (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Real.log_nonneg hR)]
  congr 2
  ring

theorem logarithmic_window_cubic_tendsto_zero (A : ℝ) :
    Tendsto (fun R : ℝ => (1 + A * Real.sqrt (Real.log R)) ^ 3 / R)
      atTop (nhds 0) := by
  have hh := (((sqrt_log_pow_div_tendsto_zero 0).add
    ((sqrt_log_pow_div_tendsto_zero 1).const_mul (3 * A))).add
    ((sqrt_log_pow_div_tendsto_zero 2).const_mul (3 * A ^ 2))).add
    ((sqrt_log_pow_div_tendsto_zero 3).const_mul (A ^ 3))
  simp only [mul_zero, add_zero] at hh
  convert hh using 1
  funext R
  ring

end GiantVortex
end
