module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A global differential Riccati inequality forces zero

A differentiable function with f² ≤ C f′ and C>0 is nondecreasing.
A positive value makes its reciprocal decrease at least at the constant
rate 1/C on an actual finite interval, contradicting its positivity.
Reflection handles a negative value. No endpoint or integrability
assumption is used.

-/

public section

open Set

namespace GiantVortex.GlobalRiccati

private theorem not_pos_of_sq_le_mul_deriv {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hf : Differentiable ℝ f)
    (hineq : ∀ x, f x ^ 2 ≤ C * deriv f x) (a : ℝ) : ¬0 < f a := by
  intro hfa
  have hnonneg_deriv : ∀ x, 0 ≤ deriv f x := by
    intro x
    exact nonneg_of_mul_nonneg_right ((sq_nonneg (f x)).trans (hineq x)) hC
  have hmono : Monotone f := monotone_of_deriv_nonneg hf hnonneg_deriv
  have hpositive : ∀ x ∈ Ici a, 0 < f x := by
    intro x hx
    exact hfa.trans_le (hmono hx)
  let g : ℝ → ℝ := fun x => (f x)⁻¹
  have hgd : ∀ x ∈ Ici a, HasDerivAt g (-deriv f x / f x ^ 2) x := by
    intro x hx
    exact (hf x).hasDerivAt.inv (hpositive x hx).ne'
  have hgdifferentiable : DifferentiableOn ℝ g (Ici a) := by
    intro x hx
    exact (hgd x hx).differentiableAt.differentiableWithinAt
  have hderiv_bound : ∀ x ∈ Ici a, deriv g x ≤ -1 / C := by
    intro x hx
    have hratio : 1 / C ≤ deriv f x / f x ^ 2 := by
      apply (div_le_div_iff₀ hC (sq_pos_of_pos (hpositive x hx))).mpr
      simpa only [one_mul, mul_one, mul_comm] using hineq x
    rw [(hgd x hx).deriv]
    simpa only [neg_div] using neg_le_neg hratio
  let b : ℝ := a + 2 * C / f a
  have hab : a ≤ b := by
    have hstep : 0 < 2 * C / f a := div_pos (mul_pos (by norm_num) hC) hfa
    dsimp only [b]
    linarith only [hstep]
  have hsec := (convex_Ici a).image_sub_le_mul_sub_of_deriv_le
    hgdifferentiable.continuousOn (hgdifferentiable.mono interior_subset)
    (C := -1 / C) (fun x hx => hderiv_bound x (interior_subset hx))
    a le_rfl b hab hab
  have hlength : (-1 / C) * (b - a) = -2 * (f a)⁻¹ := by
    dsimp only [b]
    field_simp [hC.ne', hfa.ne']
    ring
  rw [hlength] at hsec
  change (f b)⁻¹ - (f a)⁻¹ ≤ -2 * (f a)⁻¹ at hsec
  have hga : 0 < (f a)⁻¹ := inv_pos.mpr hfa
  have hgb : 0 < (f b)⁻¹ := inv_pos.mpr (hpositive b hab)
  linarith only [hsec, hga, hgb]

/-- The only globally differentiable real solution of an actual Riccati
inequality f² ≤ C f′, with C>0, is the zero function. -/
theorem eq_zero_of_sq_le_mul_deriv {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hf : Differentiable ℝ f)
    (hineq : ∀ x, f x ^ 2 ≤ C * deriv f x) : f = 0 := by
  have hnonpos : ∀ x, f x ≤ 0 := fun x =>
    le_of_not_gt (not_pos_of_sq_le_mul_deriv hC hf hineq x)
  let g : ℝ → ℝ := fun x => -f (-x)
  have hgdiff : Differentiable ℝ g := (hf.comp differentiable_id.neg).neg
  have hgd : ∀ x, deriv g x = deriv f (-x) := by
    intro x
    change deriv (fun t => -f (-t)) x = deriv f (-x)
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  have hgineq : ∀ x, g x ^ 2 ≤ C * deriv g x := by
    intro x
    rw [hgd x]
    simpa only [g, neg_sq] using hineq (-x)
  have hgnonpos : ∀ x, g x ≤ 0 := fun x =>
    le_of_not_gt (not_pos_of_sq_le_mul_deriv hC hgdiff hgineq x)
  funext x
  change f x = 0
  apply le_antisymm (hnonpos x)
  have h := hgnonpos (-x)
  simpa only [g, neg_neg, neg_nonpos] using h

end GiantVortex.GlobalRiccati

end
