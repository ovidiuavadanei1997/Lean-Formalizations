module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! Eventual geometry of fixed multiples of the square root of the logarithm. -/

public section
open Filter
namespace GiantVortex

theorem sqrt_log_tendsto_atTop :
    Tendsto (fun R : ℝ => Real.sqrt (Real.log R)) atTop atTop := by
  simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      Real.tendsto_log_atTop

theorem sqrt_log_div_tendsto_zero :
    Tendsto (fun R : ℝ => Real.sqrt (Real.log R) / R) atTop (nhds 0) := by
  simpa only [Real.sqrt_eq_rpow, Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (1 / 2) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero

theorem logarithmic_window_eventually (A K : ℝ) (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop,
      2 < R ∧ K < A * Real.sqrt (Real.log R) ∧
        2 * (A * Real.sqrt (Real.log R)) < R / 2 := by
  have hg := sqrt_log_tendsto_atTop.const_mul_atTop hA
  have hs := sqrt_log_div_tendsto_zero.const_mul (2 * A)
  simp only [mul_zero] at hs
  filter_upwards [eventually_gt_atTop (2 : ℝ), hg.eventually_gt_atTop K,
    hs.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with R hR hK hs
  refine ⟨hR, hK, ?_⟩
  have h := (div_lt_iff₀ (show 0 < R by linarith only [hR])).mp
    (show 2 * A * Real.sqrt (Real.log R) / R < 1 / 2 by
      simpa only [mul_div_assoc] using hs)
  linarith only [h]

end GiantVortex
end
