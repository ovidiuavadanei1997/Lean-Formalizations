module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! Division by physical radius in the origin weighted estimates. -/

public section
namespace GiantVortex.RadialOrigin

theorem div_radius_power_bound {r v A σ : ℝ} (hr : 0 < r)
    (hv : |v| ≤ A * r ^ σ) : |v / r| ≤ A * r ^ (σ - 1) := by
  simpa only [abs_div, abs_of_pos hr, Real.rpow_sub hr, Real.rpow_one, mul_div_assoc] using
    div_le_div_of_nonneg_right hv hr.le

theorem magnetic_radius_power_bound {r v A σ N a : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hv : |v| ≤ A * r ^ σ) :
    |N ^ 2 * a ^ 2 * (v / r ^ 2)| ≤ N ^ 2 * (A * r ^ (σ - 2)) := by
  have hdiv : |v / r ^ 2| ≤ A * r ^ (σ - 2) := by
    simpa only [div_div, ← pow_two, sub_sub, one_add_one_eq_two] using
      div_radius_power_bound hr (div_radius_power_bound hr hv)
  have hcoef : N ^ 2 * a ^ 2 ≤ N ^ 2 := by
    simpa only [one_pow, mul_one] using
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha zero_le_one).mpr ha1) (sq_nonneg N)
  simpa only [abs_mul, abs_pow, sq_abs] using
    mul_le_mul hcoef hdiv (abs_nonneg (v / r ^ 2)) (sq_nonneg N)

end GiantVortex.RadialOrigin
end
