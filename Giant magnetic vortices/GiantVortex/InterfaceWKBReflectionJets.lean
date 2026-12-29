module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-! Actual first and second within jets under inward reflection. -/

public section
open Set
namespace GiantVortex.InterfaceWKB

theorem reflected_first_jet {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s : Set ℝ} {x : ℝ} (hs : UniqueDiffWithinAt ℝ s x) :
    derivWithin (fun t => f (-t)) s x = -deriv f (-x) := by
  simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
    (((hf.differentiable (by norm_num) (-x)).hasDerivAt.comp x
      (hasDerivAt_id x).neg).hasDerivWithinAt.derivWithin hs)

theorem reflected_second_jet {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s : Set ℝ} {x : ℝ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    derivWithin (derivWithin (fun t => f (-t)) s) s x = deriv (deriv f) (-x) := by
  exact
    let hd : Differentiable ℝ (deriv f) :=
      hf.differentiable_deriv_two
    let hj : HasDerivWithinAt (fun t => -deriv f (-t)) (deriv (deriv f) (-x)) s x := by
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one, neg_neg] using
        (((hd (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).fun_neg).hasDerivWithinAt
    (hj.congr_of_mem (fun y hy => reflected_first_jet hf (hs y hy)) hx).derivWithin (hs x hx)

end GiantVortex.InterfaceWKB
end
