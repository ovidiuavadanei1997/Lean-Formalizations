module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact cancellation in the second derivative of the positive radial symbol. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem second_symbol_cancellation {β r Γ Γ₁ Γ₂ p p₁ p₂ : ℝ}
    (hr : r ≠ 0) (hp : p ≠ 0)
    (hs : p ^ 2 = Γ ^ 2 - β - 1 / (4 * r ^ 2))
    (hfirst : p * p₁ = Γ * Γ₁ - 1 / (4 * r ^ 3))
    (hsecond : p * p₂ + p₁ ^ 2 = Γ₁ ^ 2 + Γ * Γ₂ - 3 / (4 * r ^ 4)) :
    p₂ = Γ * Γ₂ / p - (β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 / p ^ 3 +
      Γ * Γ₁ / (2 * r ^ 3 * p ^ 3) - 1 / (16 * r ^ 6 * p ^ 3) -
        3 / (4 * r ^ 4 * p) := by
  have h₁ : p₁ = (Γ * Γ₁ - 1 / (4 * r ^ 3)) / p := (eq_div_iff hp).mpr (by simpa only [mul_comm] using hfirst)
  have h₂ : p₂ = (Γ₁ ^ 2 + Γ * Γ₂ - 3 / (4 * r ^ 4) - p₁ ^ 2) / p := (eq_div_iff hp).mpr (by simpa only [mul_comm] using eq_sub_of_add_eq hsecond)
  have hβ : β = Γ ^ 2 - p ^ 2 - 1 / (4 * r ^ 2) := by linarith only [hs]
  rw [h₂, h₁, hβ]
  field_simp [hr, hp]
  ring

end GiantVortex.RadialFiniteWeber
end
