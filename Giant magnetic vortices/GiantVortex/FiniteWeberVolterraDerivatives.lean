module

public import GiantVortex.FiniteWeberVolterraValues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

open Set MeasureTheory Real
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

@[expose] noncomputable def terminalSlope (p E f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  -(2 * p x) * exp (2 * action p a x) *
    ∫ s in x..b, weightedDensity p E f a (-2) s

@[expose] noncomputable def initialSlope (p E f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (2 * p x) * exp (-2 * action p a x) *
    ∫ s in a..x, weightedDensity p E f a 2 s

theorem hasDerivWithinAt_terminalValue {a b x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt (terminalValue p E f a b) (terminalSlope p E f a b x) (Icc a b) x := by
  have hd := primitive_hasDerivWithinAt_left (continuousOn_density hp hE hf hp0) hx
  have hw := primitive_hasDerivWithinAt_left (continuousOn_weightedDensity hp hE hf hp0 (-2)) hx
  have he := ((hasDerivWithinAt_action p hp hx).const_mul 2).exp
  apply (hd.sub (he.mul hw)).congr_deriv
  have hex : exp (2 * action p a x) * exp (-2 * action p a x) = 1 := by
    rw [neg_mul, Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)]
  dsimp only [weightedDensity, terminalSlope]
  linear_combination density p E f x * hex

theorem hasDerivWithinAt_initialValue {a b x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt (initialValue p E f a) (initialSlope p E f a x) (Icc a b) x := by
  have hd := primitive_hasDerivWithinAt_right (continuousOn_density hp hE hf hp0) hx
  have hw := primitive_hasDerivWithinAt_right (continuousOn_weightedDensity hp hE hf hp0 2) hx
  have he := ((hasDerivWithinAt_action p hp hx).const_mul (-2)).exp
  apply (hd.sub (he.mul hw)).congr_deriv
  have hex : exp (-2 * action p a x) * exp (2 * action p a x) = 1 := by
    rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  dsimp only [weightedDensity, initialSlope]
  linear_combination -(density p E f x) * hex

theorem derivWithin_terminalValue {a b x : ℝ} {p E f : ℝ → ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    derivWithin (terminalValue p E f a b) (Icc a b) x = terminalSlope p E f a b x := by
  exact (hasDerivWithinAt_terminalValue hp hE hf hp0 hx).derivWithin (uniqueDiffOn_Icc hab x hx)

theorem derivWithin_initialValue {a b x : ℝ} {p E f : ℝ → ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    derivWithin (initialValue p E f a) (Icc a b) x = initialSlope p E f a x := by
  exact (hasDerivWithinAt_initialValue hp hE hf hp0 hx).derivWithin (uniqueDiffOn_Icc hab x hx)

@[simp] theorem terminalValue_endpoint (p E f : ℝ → ℝ) (a b : ℝ) :
    terminalValue p E f a b b = 0 := by
  simp only [terminalValue, intervalIntegral.integral_same, mul_zero, sub_self]

@[simp] theorem terminalSlope_endpoint (p E f : ℝ → ℝ) (a b : ℝ) :
    terminalSlope p E f a b b = 0 := by
  simp only [terminalSlope, intervalIntegral.integral_same, mul_zero]

@[simp] theorem initialValue_endpoint (p E f : ℝ → ℝ) (a : ℝ) :
    initialValue p E f a a = 0 := by
  simp only [initialValue, intervalIntegral.integral_same, mul_zero, sub_self]

@[simp] theorem initialSlope_endpoint (p E f : ℝ → ℝ) (a : ℝ) :
    initialSlope p E f a a = 0 := by
  simp only [initialSlope, intervalIntegral.integral_same, mul_zero]

end GiantVortex.FiniteWeberVolterra

end
