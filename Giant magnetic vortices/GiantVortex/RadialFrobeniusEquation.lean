module

public import GiantVortex.RadialFrobeniusSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
import GiantVortex.ScalarFrobeniusEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The entire regular factor solves the radial Frobenius equation. -/

public section
namespace GiantVortex.RadialFrobenius

theorem regularFactor_equation (n : ℕ) (a b x : ℝ) :
    x * deriv (deriv (regularFactor n a b)) x + ((n : ℝ) + 1) *
      deriv (regularFactor n a b) x = (a + b * x) * regularFactor n a b x := by
  apply ScalarPowerSeries.frobenius_equation n a b (regularFactor_hasFPowerSeries n a b)
  · rw [coefficient_zero, coefficient_one]
    field_simp
  · intro k
    rw [coefficient_add_two]
    exact mul_div_cancel₀ _ (ne_of_gt (by positivity))

end GiantVortex.RadialFrobenius
end
