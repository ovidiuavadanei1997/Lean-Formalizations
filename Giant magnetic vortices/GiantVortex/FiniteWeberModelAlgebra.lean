module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cancellation of the first symbol derivative in the model coefficient. -/

public section
namespace GiantVortex.FiniteWeber

theorem model_coefficient_identity (p q r σ : ℝ) (hp : p ≠ 0) :
    σ * q - (r * (2 * p) - q * (2 * q)) / (2 * p) ^ 2 +
      (σ * p - q / (2 * p)) ^ 2 =
    σ ^ 2 * p ^ 2 + (3 / 4 : ℝ) * q ^ 2 / p ^ 2 - (1 / 2 : ℝ) * r / p := by
  field_simp
  ring

end GiantVortex.FiniteWeber
end
