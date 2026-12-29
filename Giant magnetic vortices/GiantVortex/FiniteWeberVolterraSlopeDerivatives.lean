module

public import GiantVortex.FiniteWeberVolterraDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory Real
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

theorem hasDerivWithinAt_terminalSlope {a b x p' : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) (hpx : HasDerivWithinAt p p' (Icc a b) x) :
    HasDerivWithinAt (terminalSlope p E f a b)
      (E x * f x + (2 * p x + p' / p x) * terminalSlope p E f a b x) (Icc a b) x := by
  have hw := primitive_hasDerivWithinAt_left (continuousOn_weightedDensity hp hE hf hp0 (-2)) hx
  have he := ((hasDerivWithinAt_action p hp hx).const_mul 2).exp
  apply ((((hpx.const_mul 2).neg).mul he).mul hw).congr_deriv
  dsimp only [terminalSlope, weightedDensity, density]
  simp only [neg_mul, Real.exp_neg]
  field_simp [(hp0 x hx).ne']
  simp only [Pi.neg_apply, Pi.mul_apply]
  ring

theorem hasDerivWithinAt_initialSlope {a b x p' : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) (hpx : HasDerivWithinAt p p' (Icc a b) x) :
    HasDerivWithinAt (initialSlope p E f a)
      (E x * f x + (-2 * p x + p' / p x) * initialSlope p E f a x) (Icc a b) x := by
  have hw := primitive_hasDerivWithinAt_right (continuousOn_weightedDensity hp hE hf hp0 2) hx
  have he := ((hasDerivWithinAt_action p hp hx).const_mul (-2)).exp
  apply (((hpx.const_mul 2).mul he).mul hw).congr_deriv
  dsimp only [initialSlope, weightedDensity, density]
  simp only [neg_mul, Real.exp_neg, Pi.mul_apply]
  field_simp [(hp0 x hx).ne']
  ring

end GiantVortex.FiniteWeberVolterra

end
