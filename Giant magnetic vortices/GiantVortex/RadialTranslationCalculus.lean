module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Affine translation and reciprocal weighting of arbitrary scalar functions.
These are calculus lemmas; they do not assume or assert radial minimizer regularity. -/

public section
namespace GiantVortex.RadialTranslationCalculus

theorem hasDerivAt_translate {f : ℝ → ℝ} {d R y : ℝ}
    (hf : HasDerivAt f d (R + y)) : HasDerivAt (fun t => f (R + t)) d y := by
  simpa only [one_smul, Function.comp_def, id_eq] using hf.scomp y ((hasDerivAt_id y).const_add R)

theorem hasDerivAt_weighted_translate {f : ℝ → ℝ} {d n R y : ℝ}
    (hf : HasDerivAt f d (R + y)) (hr : R + y ≠ 0) :
    HasDerivAt (fun t => n / (R + t) * f (R + t))
      (n / (R + y) * d - n / (R + y) ^ 2 * f (R + y)) y := by
  convert (((hasDerivAt_const y n).div ((hasDerivAt_id y).const_add R) hr).mul
    (hasDerivAt_translate hf)) using 1
  · rfl
  · simp only [id_eq, Pi.div_apply]
    ring

theorem hasDerivAt_reciprocal_square (n R y : ℝ) (hr : R + y ≠ 0) :
    HasDerivAt (fun t => n / (R + t) ^ 2) (-2 * n / (R + y) ^ 3) y := by
  have ha : HasDerivAt (fun t : ℝ => R + t) 1 y := (hasDerivAt_id y).const_add R
  convert (hasDerivAt_const y n).div (ha.pow 2)
    (pow_ne_zero 2 hr) using 1
  simp only [Pi.pow_apply]
  field_simp [hr]
  ring

theorem hasDerivAt_weighted_translate_first {f g : ℝ → ℝ} {d e n R y : ℝ}
    (hf : HasDerivAt f d (R + y)) (hg : HasDerivAt g e (R + y))
    (hgd : g (R + y) = d) (hr : R + y ≠ 0) :
    HasDerivAt (fun t => n / (R + t) * g (R + t) - n / (R + t) ^ 2 * f (R + t))
      (n / (R + y) * e - 2 * n / (R + y) ^ 2 * d +
        2 * n / (R + y) ^ 3 * f (R + y)) y := by
  convert HasDerivAt.sub (hasDerivAt_weighted_translate (n := n) hg hr)
    ((hasDerivAt_reciprocal_square n R y hr).mul (hasDerivAt_translate hf)) using 1
  rw [hgd]
  ring

end GiantVortex.RadialTranslationCalculus
end
