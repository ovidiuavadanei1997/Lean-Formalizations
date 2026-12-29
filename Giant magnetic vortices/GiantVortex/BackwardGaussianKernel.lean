module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Gaussian control of the actual finite backward integrating factor. -/

public section
open Set MeasureTheory
namespace GiantVortex

theorem backward_kernel_le_gaussian {a : ℝ → ℝ} {s T c : ℝ}
    (hsT : s ≤ T) (ha : ContinuousOn a (Icc s T))
    (hlower : ∀ t ∈ Icc s T, 2 * c * t ≤ a t) :
    Real.exp (-(∫ t in s..T, a t)) ≤ Real.exp (-c * (T ^ 2 - s ^ 2)) := by
  have hlinear : IntervalIntegrable (fun t : ℝ => 2 * c * t) volume s T :=
    (show Continuous (fun t : ℝ => 2 * c * t) by fun_prop).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on hsT hlinear
    (ContinuousOn.intervalIntegrable_of_Icc hsT ha) hlower
  rw [intervalIntegral.integral_const_mul, integral_id] at hi
  apply Real.exp_le_exp.mpr
  have heq : 2 * c * ((T ^ 2 - s ^ 2) / 2) = c * (T ^ 2 - s ^ 2) := by ring
  rw [heq] at hi
  simpa only [neg_mul] using neg_le_neg hi

end GiantVortex
end
