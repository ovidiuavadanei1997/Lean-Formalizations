module

public import GiantVortex.MovingPowerGaussianAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite-radius error on the subcubic moving window. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.CoreWKB

theorem tendsto_moving_cube_over_radius {α : ℝ} (hα : α < 1 / 3) :
    Tendsto (fun R : ℝ => (R ^ α) ^ 3 / R) atTop (𝓝 0) := by
  have hg : 0 < 1 - α * 3 := by linarith only [hα]
  have ht := tendsto_rpow_neg_atTop hg
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have he : -(1 - α * 3) = α * 3 - 1 := by ring
  rw [he, Real.rpow_sub hR, Real.rpow_mul hR.le, Real.rpow_one]
  norm_num only [Real.rpow_ofNat]

theorem eventually_moving_cube_small {α H ε : ℝ}
    (hα : α < 1 / 3) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, H * ((R ^ α) ^ 3 / R) < ε := by
  exact ((tendsto_moving_cube_over_radius hα).const_mul H).eventually_lt_const
    (by simpa only [mul_zero] using hε)

end GiantVortex.CoreWKB
end
