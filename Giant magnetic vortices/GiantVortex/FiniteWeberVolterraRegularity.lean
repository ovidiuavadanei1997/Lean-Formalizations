module

public import GiantVortex.FiniteWeberVolterraDerivatives
import Mathlib.Tactic.NormNum

public section

open Set MeasureTheory Real
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

theorem contDiffOn_two_of_hasDerivWithinAt {a b : ℝ} (hab : a < b) {f df : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (df x) (Icc a b) x)
    (hdf : ContDiffOn ℝ 1 df (Icc a b)) : ContDiffOn ℝ 2 f (Icc a b) := by
  exact (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Icc hab)).2
    ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp,
      hdf.congr (fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc hab x hx))⟩

theorem contDiffOn_terminalSlope {a b : ℝ} {p E f : ℝ → ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s) :
    ContDiffOn ℝ 1 (terminalSlope p E f a b) (Icc a b) := by
  have hB := contDiffOn_one_of_hasDerivWithinAt hab
    (fun x hx => primitive_hasDerivWithinAt_left
      (continuousOn_weightedDensity hp.continuousOn hE hf hp0 (-2)) hx)
    (continuousOn_weightedDensity hp.continuousOn hE hf hp0 (-2)).neg
  have hS : ContDiffOn ℝ 1 (action p a) (Icc a b) :=
    (contDiffOn_action p hab hp).of_le (by norm_num)
  exact (((contDiffOn_const.mul hp).neg).mul
    (contDiffOn_const.mul hS).exp).mul hB

theorem contDiffOn_initialSlope {a b : ℝ} {p E f : ℝ → ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s) :
    ContDiffOn ℝ 1 (initialSlope p E f a) (Icc a b) := by
  have hB := contDiffOn_one_of_hasDerivWithinAt hab
    (fun x hx => primitive_hasDerivWithinAt_right
      (continuousOn_weightedDensity hp.continuousOn hE hf hp0 2) hx)
    (continuousOn_weightedDensity hp.continuousOn hE hf hp0 2)
  have hS : ContDiffOn ℝ 1 (action p a) (Icc a b) :=
    (contDiffOn_action p hab hp).of_le (by norm_num)
  exact (((contDiffOn_const.mul hp)).mul
    (contDiffOn_const.mul hS).exp).mul hB

theorem contDiffOn_terminalValue {a b : ℝ} {p E f : ℝ → ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s) :
    ContDiffOn ℝ 2 (terminalValue p E f a b) (Icc a b) := by
  exact contDiffOn_two_of_hasDerivWithinAt hab
    (fun x hx => hasDerivWithinAt_terminalValue hp.continuousOn hE hf hp0 hx)
    (contDiffOn_terminalSlope hab hp hE hf hp0)

theorem contDiffOn_initialValue {a b : ℝ} {p E f : ℝ → ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s) :
    ContDiffOn ℝ 2 (initialValue p E f a) (Icc a b) := by
  exact contDiffOn_two_of_hasDerivWithinAt hab
    (fun x hx => hasDerivWithinAt_initialValue hp.continuousOn hE hf hp0 hx)
    (contDiffOn_initialSlope hab hp hE hf hp0)

end GiantVortex.FiniteWeberVolterra

end
