module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact normalized algebra behind the inward magnetic jets. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_value_error_identity {n R η a : ℝ} (hR : R ≠ 0) (hu : R - η ≠ 0) :
    n / (R - η) * a - (2 * n / R ^ 2) * η =
      (n / R ^ 2) * (R / (R - η)) *
        (η ^ 2 / R + R * (a - (1 - (R - η) ^ 2 / R ^ 2))) := by
  field_simp [hR, hu]
  ring

theorem magnetic_first_error_identity {n R η a a' : ℝ} (hR : R ≠ 0) (hu : R - η ≠ 0) :
    n / (R - η) ^ 2 * a - n / (R - η) * a' - 2 * n / R ^ 2 =
      (n / R ^ 2) * (R / (R - η)) ^ 2 *
        ((2 - η / R) * (η / R) + (a - (1 - (R - η) ^ 2 / R ^ 2))) -
      (n / R ^ 2) * (R / (R - η)) * (R * (a' + 2 * (R - η) / R ^ 2)) := by
  field_simp [hR, hu]
  ring

end GiantVortex.RadialCore
end
