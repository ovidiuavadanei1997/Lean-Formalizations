module

public import GiantVortex.FiniteWeberNormalization
public import GiantVortex.FiniteWeberBasis
import Mathlib.Tactic.Ring

/-! Constant rescaling preserves the equation and normalizes the frame. -/

public section
open Set
namespace GiantVortex.FiniteWeber

theorem ode_div_const {s : Set ℝ} {V f : ℝ → ℝ} (c : ℝ)
    (hODE : ∀ x ∈ s, derivWithin (derivWithin f s) s x = V x * f x) :
    ∀ x ∈ s, derivWithin (derivWithin (fun t => f t / c) s) s x =
      V x * (f x / c) := by
  intro x hx
  have hfirst : derivWithin (fun t => f t / c) s = fun t => derivWithin f s t / c :=
    funext (fun _ => derivWithin_div_const f c)
  rw [hfirst, derivWithin_div_const, hODE x hx]
  ring

end GiantVortex.FiniteWeber
end
