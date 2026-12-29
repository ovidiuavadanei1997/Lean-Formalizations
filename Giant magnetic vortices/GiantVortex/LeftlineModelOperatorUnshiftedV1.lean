module

public import GiantVortex.LeftlineActualModelOperatorV1
public import GiantVortex.PrivateWeberRawReflection
import Mathlib.Tactic.Ring

/-! The exact input translation from the fixed-ray model operator back to
its source improper integral. Translation has Jacobian one. -/

public section

open Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.LeftlineModelOperatorUnshiftedV1

open PrivateWeberVolterra LeftlineModelRowsV1 LeftlineActualModelOperatorV1

/-- The literal unweighted source operator on the original reflected input ray. -/
theorem modelOperator_apply_unshifted {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    modelOperator hνlo hwindow hY hcut ν F y =
      -modelCoefficient ν * ∫ s : ℝ in Ici Y,
        reflectedKernel ν y s * extendRight Y F s / s ^ 2 := by
  rw [modelOperator_apply_shifted]
  calc
    (∫ t : ℝ in Ici 0, shiftedModelRow ν Y y t * F (projIci Y (Y + t))) =
        ∫ t : ℝ in Ici 0, -modelCoefficient ν *
          (reflectedKernel ν y (Y + t) * extendRight Y F (Y + t) / (Y + t) ^ 2) := by
      congr 1
      funext t
      change (-modelCoefficient ν * reflectedKernel ν y (Y + t) / (Y + t) ^ 2) *
        F (projIci Y (Y + t)) = -modelCoefficient ν *
          (reflectedKernel ν y (Y + t) * F (projIci Y (Y + t)) / (Y + t) ^ 2)
      ring
    _ = -modelCoefficient ν *
        ∫ t : ℝ in Ici 0,
          reflectedKernel ν y (Y + t) * extendRight Y F (Y + t) / (Y + t) ^ 2 :=
      integral_const_mul _ _
    _ = _ := by
      congr 1
      simpa only [add_zero] using integral_Ici_add_left
        (fun s : ℝ => reflectedKernel ν y s * extendRight Y F s / s ^ 2) Y 0

end GiantVortex.LeftlineModelOperatorUnshiftedV1

end
