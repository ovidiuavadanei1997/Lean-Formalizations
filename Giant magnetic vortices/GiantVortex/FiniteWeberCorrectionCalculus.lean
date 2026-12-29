module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine within-set product jets for a multiplicative correction. -/

public section
open Set
namespace GiantVortex.FiniteWeberCorrection

/-- First product jet, retaining actual within derivatives of both factors. -/
theorem derivWithin_mul_one_add {s : Set ℝ} {M w : ℝ → ℝ} {x : ℝ}
    (hM : DifferentiableWithinAt ℝ M s x) (hw : DifferentiableWithinAt ℝ w s x) :
    derivWithin (fun y => M y * (1 + w y)) s x =
      derivWithin M s x * (1 + w x) + M x * derivWithin w s x := by
  rw [derivWithin_fun_mul hM (hw.const_add 1), derivWithin_const_add]

/-- Second product jet on a set with unique derivatives, including interval endpoints. -/
theorem second_derivWithin_mul_one_add {s : Set ℝ} {M w : ℝ → ℝ} {x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hM : ContDiffOn ℝ 2 M s) (hw : ContDiffOn ℝ 2 w s)
    (hx : x ∈ s) :
    derivWithin (derivWithin (fun y => M y * (1 + w y)) s) s x =
      derivWithin (derivWithin M s) s x * (1 + w x) +
        2 * derivWithin M s x * derivWithin w s x +
          M x * derivWithin (derivWithin w s) s x := by
  have hMd : DifferentiableOn ℝ M s := hM.differentiableOn (by norm_num)
  have hwd : DifferentiableOn ℝ w s := hw.differentiableOn (by norm_num)
  have hMdd : DifferentiableOn ℝ (derivWithin M s) s :=
    (hM.derivWithin hs (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hwdd : DifferentiableOn ℝ (derivWithin w s) s :=
    (hw.derivWithin hs (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hfirst : EqOn (derivWithin (fun y => M y * (1 + w y)) s)
      (fun y => derivWithin M s y * (1 + w y) + M y * derivWithin w s y) s :=
    fun y hy => derivWithin_mul_one_add (hMd y hy) (hwd y hy)
  have hsecond := ((hMdd x hx).hasDerivWithinAt.mul
    ((hwd x hx).hasDerivWithinAt.const_add 1)).add
      ((hMd x hx).hasDerivWithinAt.mul (hwdd x hx).hasDerivWithinAt)
  have heq := (hsecond.congr_of_mem (fun y hy => hfirst hy) hx).derivWithin (hs x hx)
  convert heq using 1
  ring

end GiantVortex.FiniteWeberCorrection
end
