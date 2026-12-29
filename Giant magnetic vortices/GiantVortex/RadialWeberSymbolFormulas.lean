module

public import GiantVortex.RadialFiniteWeberSymbolCalculus

/-! Exact finite symbol-jet formulas for convergence. All derivatives are
the actual closed-domain derivatives; both curvature derivatives remain. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

theorem radial_symbol_derivative_formulas {s : Set ℝ} {p Γ : ℝ → ℝ} {β R x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : ContDiffOn ℝ 2 p s) (hΓ : ContDiffOn ℝ 2 Γ s)
    (hR : ∀ η ∈ s, R - η ≠ 0)
    (heq : ∀ η ∈ s, p η ^ 2 = Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (hx : x ∈ s) (hpx : p x ≠ 0) :
    derivWithin p s x = (Γ x * derivWithin Γ s x - 1 / (4 * (R - x) ^ 3)) / p x ∧
      derivWithin (derivWithin p s) s x =
        ((derivWithin Γ s x) ^ 2 + Γ x * derivWithin (derivWithin Γ s) s x -
          3 / (4 * (R - x) ^ 4) - (derivWithin p s x) ^ 2) / p x := by
  refine ⟨(eq_div_iff hpx).mpr ?_, (eq_div_iff hpx).mpr ?_⟩
  · simpa only [mul_comm] using radial_symbol_first_relation hs hp hΓ hR heq hx
  · calc
      _ = p x * derivWithin (derivWithin p s) s x := mul_comm _ _
      _ = _ := eq_sub_of_add_eq (radial_symbol_second_relation hs hp hΓ hR heq hx)

end GiantVortex.RadialFiniteWeber
end
