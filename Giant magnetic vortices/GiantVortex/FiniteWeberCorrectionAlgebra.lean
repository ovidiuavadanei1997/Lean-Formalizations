module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact cancellation of the transport term in a multiplicative correction. -/

public section
namespace GiantVortex.FiniteWeberCorrection

/-- The correction transport cancels the two first-derivative cross terms. -/
theorem correction_transport_cancellation (σ p q V E M w wp : ℝ) (hp : p ≠ 0) :
    (V * M) * (1 + w) + 2 * ((σ * p - q / (2 * p)) * M) * wp +
      M * (E * (1 + w) + (-2 * σ * p + q / p) * wp) =
        (V + E) * (M * (1 + w)) := by
  field_simp
  ring

end GiantVortex.FiniteWeberCorrection
end
