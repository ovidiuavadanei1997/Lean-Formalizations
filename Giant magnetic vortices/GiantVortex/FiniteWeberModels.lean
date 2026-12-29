module

public import GiantVortex.FiniteWeberAction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal finite WKB models with either sign of the action. -/

public section
open Set MeasureTheory
namespace GiantVortex.FiniteWeber

@[expose] noncomputable def model (p : ℝ → ℝ) (a σ c x : ℝ) : ℝ :=
  c * (Real.sqrt (p x))⁻¹ * Real.exp (σ * action p a x)

theorem contDiffOn_model {a b : ℝ} (p : ℝ → ℝ) (σ c : ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 < p x) :
    ContDiffOn ℝ 2 (model p a σ c) (Icc a b) := by
  exact (contDiffOn_const.mul ((hp.sqrt (fun x hx => (hp0 x hx).ne')).inv
    (fun x hx => (Real.sqrt_pos.mpr (hp0 x hx)).ne'))).mul
      ((contDiffOn_const.mul (contDiffOn_action p hab (hp.of_le (by norm_num)))).exp)

theorem hasDerivWithinAt_inv_sqrt {s : Set ℝ} {p : ℝ → ℝ} {x p' : ℝ}
    (hp : HasDerivWithinAt p p' s x) (hp0 : 0 < p x) :
    HasDerivWithinAt (fun y => (Real.sqrt (p y))⁻¹)
      (-(p' / (2 * p x)) * (Real.sqrt (p x))⁻¹) s x := by
  convert (hp.sqrt hp0.ne').inv (Real.sqrt_pos.mpr hp0).ne' using 1
  rw [Real.sq_sqrt hp0.le]
  ring

theorem hasDerivWithinAt_model {a b x p' : ℝ} (p : ℝ → ℝ) (σ c : ℝ)
    (hp : ContinuousOn p (Icc a b)) (hx : x ∈ Icc a b) (hp0 : 0 < p x)
    (hpx : HasDerivWithinAt p p' (Icc a b) x) :
    HasDerivWithinAt (model p a σ c)
      ((σ * p x - p' / (2 * p x)) * model p a σ c x) (Icc a b) x := by
  convert ((hasDerivWithinAt_inv_sqrt hpx hp0).const_mul c).mul
    (((hasDerivWithinAt_action p hp hx).const_mul σ).exp) using 1
  · rfl
  dsimp only [model]
  ring

end GiantVortex.FiniteWeber
end
