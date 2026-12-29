module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The linear kernel for the CHMO left Volterra problem

These exact improper-integral calculations support a future nonlinear
contraction argument. They do not assert that the nonlinear left germ or a
global CHMO interface exists.
-/

public section

open MeasureTheory Set

namespace GiantVortex.CHMO

/-- Split the scalar Green kernel against exponential forcing into the two
integrable exponential modes. -/
theorem left_kernel_exp_split {q : ℝ} (hq : 0 < q) (p x t : ℝ) :
    Real.sinh (q * (x - t)) / q * Real.exp (p * t) =
      (Real.exp (q * x) * Real.exp ((p - q) * t) -
        Real.exp (-q * x) * Real.exp ((p + q) * t)) / (2 * q) := by
  have hminus : Real.exp (q * (x - t)) * Real.exp (p * t) =
      Real.exp (q * x) * Real.exp ((p - q) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hplus : Real.exp (-(q * (x - t))) * Real.exp (p * t) =
      Real.exp (-q * x) * Real.exp ((p + q) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq]
  calc
    (Real.exp (q * (x - t)) - Real.exp (-(q * (x - t)))) / 2 / q *
        Real.exp (p * t) =
      (Real.exp (q * (x - t)) * Real.exp (p * t) -
        Real.exp (-(q * (x - t))) * Real.exp (p * t)) / (2 * q) := by
      field_simp [ne_of_gt hq]
    _ = _ := by rw [hminus, hplus]

/-- Faster exponential decay of the forcing than the kernel rate ensures
integrability at negative infinity. -/
theorem integrableOn_left_kernel_exp {q p : ℝ} (hq : 0 < q) (hqp : q < p) (x : ℝ) :
    IntegrableOn
      (fun t : ℝ => Real.sinh (q * (x - t)) / q * Real.exp (p * t)) (Iic x) := by
  have hminus := (integrableOn_exp_mul_Iic (sub_pos.mpr hqp) x).const_mul
    (Real.exp (q * x))
  have hplus := (integrableOn_exp_mul_Iic (by linarith : 0 < p + q) x).const_mul
    (Real.exp (-q * x))
  have h := (hminus.sub hplus).div_const (2 * q)
  simpa only [IntegrableOn, left_kernel_exp_split hq, Pi.sub_apply] using h

/-- The exact response of the left Green kernel to exponential forcing.
The strict rate gap is the integrability condition, not an assumed estimate. -/
theorem integral_left_kernel_exp {q p : ℝ} (hq : 0 < q) (hqp : q < p) (x : ℝ) :
    (∫ t : ℝ in Iic x, Real.sinh (q * (x - t)) / q * Real.exp (p * t)) =
      Real.exp (p * x) / (p ^ 2 - q ^ 2) := by
  have hminus := (integrableOn_exp_mul_Iic (sub_pos.mpr hqp) x).const_mul
    (Real.exp (q * x))
  have hplus := (integrableOn_exp_mul_Iic (by linarith : 0 < p + q) x).const_mul
    (Real.exp (-q * x))
  have heminus : Real.exp (q * x) * Real.exp ((p - q) * x) = Real.exp (p * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heplus : Real.exp (-q * x) * Real.exp ((p + q) * x) = Real.exp (p * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [left_kernel_exp_split hq]
  rw [integral_div, integral_sub hminus hplus, integral_const_mul, integral_const_mul,
    integral_exp_mul_Iic (sub_pos.mpr hqp),
    integral_exp_mul_Iic (by linarith : 0 < p + q)]
  rw [← mul_div_assoc, ← mul_div_assoc, heminus, heplus]
  have hqne : q ≠ 0 := ne_of_gt hq
  have hmne : p - q ≠ 0 := ne_of_gt (sub_pos.mpr hqp)
  have hpne : p + q ≠ 0 := ne_of_gt (by linarith : 0 < p + q)
  have hdpos : 0 < (p - q) * (p + q) :=
    mul_pos (sub_pos.mpr hqp) (by linarith)
  have hdne : p ^ 2 - q ^ 2 ≠ 0 := ne_of_gt (by nlinarith only [hdpos])
  field_simp [hqne, hmne, hpne, hdne]
  ring

end GiantVortex.CHMO

end
