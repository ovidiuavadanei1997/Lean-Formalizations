module

public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Generic normalized Wronskian coordinates for scalar inhomogeneous equations. -/

public section
namespace GiantVortex.WronskianCoordinates

/-- The coefficient of one homogeneous mode has derivative given by the forcing. -/
theorem hasDerivWithinAt_coefficient
    {D : Set ℝ} {u up v vp w : ℝ → ℝ} {x P Q F : ℝ}
    (hu : HasDerivWithinAt u (up x) D x)
    (hup : HasDerivWithinAt up (P * up x + Q * u x + F) D x)
    (hv : HasDerivWithinAt v (vp x) D x)
    (hvp : HasDerivWithinAt vp (P * vp x + Q * v x) D x)
    (hw : HasDerivWithinAt w (P * w x) D x) (hwn : w x ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => (u t * vp t - up t * v t) / w t)
      (-F * v x / w x) D x := by
  refine (((hu.mul hvp).sub (hup.mul hv)).div hw hwn).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp [hwn]
  ring

/-- The companion coefficient has the opposite forcing sign. -/
theorem hasDerivWithinAt_companion_coefficient
    {D : Set ℝ} {u up v vp w : ℝ → ℝ} {x P Q F : ℝ}
    (hu : HasDerivWithinAt u (up x) D x)
    (hup : HasDerivWithinAt up (P * up x + Q * u x + F) D x)
    (hv : HasDerivWithinAt v (vp x) D x)
    (hvp : HasDerivWithinAt vp (P * vp x + Q * v x) D x)
    (hw : HasDerivWithinAt w (P * w x) D x) (hwn : w x ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => (v t * up t - vp t * u t) / w t)
      (F * v x / w x) D x := by
  convert (hasDerivWithinAt_coefficient hu hup hv hvp hw hwn).neg using 1
  · funext t
    simp only [Pi.neg_apply]
    ring
  · ring

/-- The two Wronskian coordinates reconstruct the original scalar value. -/
theorem reconstruction {k kp i ip u up w : ℝ} (hw : w ≠ 0)
    (hdet : k * ip - kp * i = w) :
    ((u * ip - up * i) / w) * k + ((k * up - kp * u) / w) * i = u := by
  convert (mul_div_cancel_right₀ u hw) using 1
  rw [← hdet]
  ring

end GiantVortex.WronskianCoordinates
end
