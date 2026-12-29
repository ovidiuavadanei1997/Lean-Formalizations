module

public import GiantVortex.InterfaceWKBSymbolCalculus
import Mathlib.Tactic.Linarith

/-! Explicit first and second symbol jets for parameter-continuity arguments. -/

public section
open Set
namespace GiantVortex.InterfaceWKB

theorem symbol_derivative_formulas {s : Set ℝ} {p Γ : ℝ → ℝ} {β x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : ContDiffOn ℝ 2 p s) (hΓ : ContDiffOn ℝ 2 Γ s)
    (heq : ∀ η ∈ s, p η ^ 2 = Γ η ^ 2 - β) (hx : x ∈ s) (hpx : p x ≠ 0) :
    derivWithin p s x = Γ x * derivWithin Γ s x / p x ∧
      derivWithin (derivWithin p s) s x =
        ((derivWithin Γ s x) ^ 2 + Γ x * derivWithin (derivWithin Γ s) s x -
          (derivWithin p s x) ^ 2) / p x := by
  exact ⟨(eq_div_iff hpx).mpr (by
      simpa only [mul_comm] using symbol_first_relation hs hp hΓ heq hx),
    (eq_div_iff hpx).mpr (by
      nlinarith only [symbol_second_relation hs hp hΓ heq hx])⟩

end GiantVortex.InterfaceWKB
end
