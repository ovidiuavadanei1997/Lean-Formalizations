/-
Copyright (c) 2026 Ovidiu-Neculai Avadanei. All rights reserved.
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Finite-window perturbation estimates for actual linear ODE paths.

The comparison follows the coefficient/path decomposition used in
the author’s Lagrangian clock work (the generic Gronwall estimate). Uniform
bounds are explicit here; consumers must derive them from their own
coefficients and solutions. This module does not assert parameter continuity
or any manuscript theorem.
-/

public section

open Set
open scoped Topology NNReal

namespace GiantVortex.LinearIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compare two actual linear ODE paths on a finite forward interval.
The operator bound is on the first coefficient, and the trajectory bound is
on the second path. No differentiability of the coefficient is required. -/
theorem norm_sub_le_gronwallBound_of_linear_paths
    {a b δ : ℝ} {L ε M : ℝ≥0}
    {A B : ℝ → E →L[ℝ] E} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hdf : ∀ t ∈ Ico a b, HasDerivWithinAt f (A t (f t)) (Ici t) t)
    (hdg : ∀ t ∈ Ico a b, HasDerivWithinAt g (B t (g t)) (Ici t) t)
    (hinit : ‖f a - g a‖ ≤ δ)
    (hA : ∀ t ∈ Ico a b, ‖A t‖ ≤ (L : ℝ))
    (hAB : ∀ t ∈ Ico a b, ‖A t - B t‖ ≤ (ε : ℝ))
    (hgBound : ∀ t ∈ Ico a b, ‖g t‖ ≤ (M : ℝ)) :
    ∀ t ∈ Icc a b,
      ‖f t - g t‖ ≤ gronwallBound δ L ((ε : ℝ) * M) (t - a) := by
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (hf.sub hg) (fun t ht => (hdf t ht).sub (hdg t ht)) hinit ?_
  intro t ht
  have he : A t (f t) - B t (g t) =
      A t (f t - g t) + (A t - B t) (g t) := by
    simp only [map_sub, sub_apply, sub_add_sub_cancel]
  exact he ▸ (norm_add_le _ _).trans (add_le_add
    ((A t).le_of_opNorm_le (hA t ht) (f t - g t))
    ((A t - B t).le_of_opNorm_le_of_le (hAB t ht) (hgBound t ht)))

end GiantVortex.LinearIVP

end
