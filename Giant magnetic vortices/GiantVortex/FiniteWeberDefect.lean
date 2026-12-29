module

public import GiantVortex.FiniteWeberAmplitude
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The literal amplitude defect and its continuous formula on the overlap. -/

public section
open Set
namespace GiantVortex.FiniteWeber

theorem amplitude_defect_eq {a b x : ℝ} (p W : ℝ → ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hx : x ∈ Icc a b) :
    W x - Real.sqrt (p x) *
      derivWithin (derivWithin (fun y => (Real.sqrt (p y))⁻¹) (Icc a b)) (Icc a b) x =
        W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
          (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x := by
  rw [inverse_sqrt_coefficient p hab hp hp0 hx]
  ring

theorem continuousOn_amplitude_defect {a b : ℝ} (p W : ℝ → ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hW : ContinuousOn W (Icc a b)) :
    ContinuousOn (fun x => W x - Real.sqrt (p x) *
      derivWithin (derivWithin (fun y => (Real.sqrt (p y))⁻¹) (Icc a b)) (Icc a b) x)
        (Icc a b) := by
  have hp₁ : ContDiffOn ℝ 1 (derivWithin p (Icc a b)) (Icc a b) :=
    hp.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hp₂ : ContinuousOn (derivWithin (derivWithin p (Icc a b)) (Icc a b)) (Icc a b) :=
    hp₁.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hformula : ContinuousOn (fun x => W x -
      (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x) (Icc a b) :=
    (hW.sub ((continuousOn_const.mul (hp₁.continuousOn.pow 2)).div (hp.continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (hp0 x hx).ne'))).add
        ((continuousOn_const.mul hp₂).div hp.continuousOn (fun x hx => (hp0 x hx).ne'))
  exact hformula.congr (fun x hx => amplitude_defect_eq p W hab hp hp0 hx)

end GiantVortex.FiniteWeber
end
