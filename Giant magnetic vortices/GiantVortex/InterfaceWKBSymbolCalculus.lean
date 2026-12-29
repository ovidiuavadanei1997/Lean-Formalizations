module

public import GiantVortex.RadialFiniteWeberDifferentiation
import Mathlib.Tactic.NormNum

/-! The two exact differential identities for a limiting square-root symbol. -/

public section
open Set
namespace GiantVortex.InterfaceWKB

theorem symbol_first_relation {s : Set ℝ} {p Γ : ℝ → ℝ} {β x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : ContDiffOn ℝ 2 p s) (hΓ : ContDiffOn ℝ 2 Γ s)
    (heq : ∀ η ∈ s, p η ^ 2 = Γ η ^ 2 - β) (hx : x ∈ s) :
    p x * derivWithin p s x = Γ x * derivWithin Γ s x := by
  simpa only [zero_div, sub_zero] using
    RadialFiniteWeber.first_square_relation hx (hs x hx)
      ((hp.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
      ((hΓ.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
      (hasDerivWithinAt_const x s β) heq

theorem symbol_second_relation {s : Set ℝ} {p Γ : ℝ → ℝ} {β x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : ContDiffOn ℝ 2 p s) (hΓ : ContDiffOn ℝ 2 Γ s)
    (heq : ∀ η ∈ s, p η ^ 2 = Γ η ^ 2 - β) (hx : x ∈ s) :
    p x * derivWithin (derivWithin p s) s x + (derivWithin p s x) ^ 2 =
      (derivWithin Γ s x) ^ 2 + Γ x * derivWithin (derivWithin Γ s) s x := by
  simpa only [zero_div, sub_zero] using
    RadialFiniteWeber.second_square_relation hx (hs x hx)
      ((hp.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
      (((hp.derivWithin hs (by norm_num) : ContDiffOn ℝ 1 (derivWithin p s) s).differentiableOn_one) x hx).hasDerivWithinAt
      ((hΓ.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
      (((hΓ.derivWithin hs (by norm_num) : ContDiffOn ℝ 1 (derivWithin Γ s) s).differentiableOn_one) x hx).hasDerivWithinAt
      (hasDerivWithinAt_const x s (0 : ℝ)) rfl rfl
      (fun η hη => by simpa only [zero_div, sub_zero] using symbol_first_relation hs hp hΓ heq hη)

end GiantVortex.InterfaceWKB
end
