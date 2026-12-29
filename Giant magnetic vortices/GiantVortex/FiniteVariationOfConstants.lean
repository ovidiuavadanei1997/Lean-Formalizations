module

public import GiantVortex.WronskianCoordinates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite terminal-value variation of constants for a genuine scalar ODE.
All derivatives are within the closed interval, including its endpoints. -/

public section
open Set MeasureTheory
namespace GiantVortex.WronskianCoordinates

/-- The two terminal Wronskian coordinates and the forcing recover the initial
value. Only forcing continuity is additional to the actual derivative chains;
no integral representation or variation identity is assumed. -/
theorem finite_variation_of_constants {a b : ℝ} {u up k kp i ip w P Q F : ℝ → ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (up x) (Icc a b) x)
    (hup : ∀ x ∈ Icc a b,
      HasDerivWithinAt up (P x * up x + Q x * u x + F x) (Icc a b) x)
    (hk : ∀ x ∈ Icc a b, HasDerivWithinAt k (kp x) (Icc a b) x)
    (hkp : ∀ x ∈ Icc a b,
      HasDerivWithinAt kp (P x * kp x + Q x * k x) (Icc a b) x)
    (hi : ∀ x ∈ Icc a b, HasDerivWithinAt i (ip x) (Icc a b) x)
    (hip : ∀ x ∈ Icc a b,
      HasDerivWithinAt ip (P x * ip x + Q x * i x) (Icc a b) x)
    (hw : ∀ x ∈ Icc a b, HasDerivWithinAt w (P x * w x) (Icc a b) x)
    (hwn : ∀ x ∈ Icc a b, w x ≠ 0)
    (hdet : ∀ x ∈ Icc a b, k x * ip x - kp x * i x = w x) :
    u a = ((u b * ip b - up b * i b) / w b) * k a +
      ((k b * up b - kp b * u b) / w b) * i a +
      ∫ s in a..b, ((k a * i s - i a * k s) / w s) * F s := by
  let cK : ℝ → ℝ := fun x => (u x * ip x - up x * i x) / w x
  have hdK : ∀ x ∈ Icc a b,
      HasDerivWithinAt cK (-F x * i x / w x) (Icc a b) x :=
    fun x hx => hasDerivWithinAt_coefficient
      (hu x hx) (hup x hx) (hi x hx) (hip x hx) (hw x hx) (hwn x hx)
  have hdI : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun t => (k t * up t - kp t * u t) / w t)
        (F x * k x / w x) (Icc a b) x :=
    fun x hx => hasDerivWithinAt_companion_coefficient
      (hu x hx) (hup x hx) (hk x hx) (hkp x hx) (hw x hx) (hwn x hx)
  have hd : ∀ x ∈ Icc a b,
      HasDerivWithinAt
        (fun t => cK t * k a + ((k t * up t - kp t * u t) / w t) * i a)
        (-(((k a * i x - i a * k x) / w x) * F x)) (Icc a b) x :=
    fun x hx => (((hdK x hx).mul_const (k a)).add
      ((hdI x hx).mul_const (i a))).congr_deriv (by ring)
  have hc : ContinuousOn
      (fun s => ((k a * i s - i a * k s) / w s) * F s) (Icc a b) :=
    (((continuousOn_const.mul (fun x hx => (hi x hx).continuousWithinAt)).sub
      (continuousOn_const.mul (fun x hx => (hk x hx).continuousWithinAt))).div
        (fun x hx => (hw x hx).continuousWithinAt) hwn).mul hF
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (mem_Icc_of_Ioo hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (ContinuousOn.intervalIntegrable_of_Icc hab hc.neg)
  have hrec : cK a * k a + ((k a * up a - kp a * u a) / w a) * i a = u a :=
    reconstruction (hwn a ⟨le_rfl, hab⟩) (hdet a ⟨le_rfl, hab⟩)
  rw [intervalIntegral.integral_neg, hrec] at hFTC
  linarith only [hFTC]

end GiantVortex.WronskianCoordinates
end
