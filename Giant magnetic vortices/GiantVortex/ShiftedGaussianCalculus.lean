module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual derivatives of the Gaussian used for the radial Langer comparison. -/

public section
namespace GiantVortex.RadialCore

theorem shifted_gaussian_hasDerivAt (B κ R x : ℝ) :
    HasDerivAt (fun r => B * Real.exp (-κ * (R - r) ^ 2))
      (2 * κ * (R - x) * (B * Real.exp (-κ * (R - x) ^ 2))) x := by
  convert (((((hasDerivAt_id' x).const_sub R).fun_pow 2).const_mul (-κ)).exp).const_mul B using 1
  ring

theorem shifted_gaussian_second_deriv (B κ R x : ℝ) :
    deriv (deriv (fun r => B * Real.exp (-κ * (R - r) ^ 2))) x =
      (4 * κ ^ 2 * (R - x) ^ 2 - 2 * κ) * (B * Real.exp (-κ * (R - x) ^ 2)) := by
  rw [show deriv (fun r => B * Real.exp (-κ * (R - r) ^ 2)) =
    (fun r => 2 * κ * (R - r) * (B * Real.exp (-κ * (R - r) ^ 2))) from
      funext (fun r => (shifted_gaussian_hasDerivAt B κ R r).deriv)]
  convert ((((hasDerivAt_id' x).const_sub R).const_mul (2 * κ)).fun_mul
    (shifted_gaussian_hasDerivAt B κ R x)).deriv using 1
  ring

end GiantVortex.RadialCore
end
