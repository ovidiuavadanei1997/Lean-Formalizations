module

public import GiantVortex.ModifiedBesselICalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Order-zero and order-one identities derived from the literal I integral. -/

noncomputable section
public section
open MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem hasDerivAt_I_zero (x : ℝ) : HasDerivAt (I 0) (I 1 x) x := by
  simpa only [I, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one,
    Nat.cast_one, one_mul] using hasDerivAt_I 0 x

private theorem hasDerivAt_exp_cos_theta (x t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (x * Real.cos s))
      (-x * (Real.exp (x * Real.cos t) * Real.sin t)) t := by
  simpa only [mul_neg, neg_mul, mul_assoc, mul_comm, mul_left_comm] using
    ((Real.hasDerivAt_cos t).const_mul x).exp

theorem integral_exp_cos_eq_mul_integral_sin_sq (x : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos t) * Real.cos t) =
      x * ∫ t in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos t) * (Real.sin t) ^ 2 := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := Real.pi)
    (u := fun t : ℝ => Real.exp (x * Real.cos t))
    (u' := fun t : ℝ => -x * (Real.exp (x * Real.cos t) * Real.sin t))
    (v := Real.sin) (v' := Real.cos)
    (by fun_prop) (by fun_prop)
    (fun t _ => hasDerivAt_exp_cos_theta x t) (fun t _ => Real.hasDerivAt_sin t)
    ((by fun_prop : Continuous (fun t : ℝ =>
      -x * (Real.exp (x * Real.cos t) * Real.sin t))).intervalIntegrable _ _)
    (Real.continuous_cos.intervalIntegrable _ _)
  simpa only [Real.sin_pi, Real.sin_zero, mul_zero, sub_zero, zero_sub, mul_assoc,
    ← pow_two, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    neg_mul, neg_neg] using h

theorem I_one_eq_mul_integral_sin_sq (x : ℝ) :
    I 1 x = x * ((1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
      Real.exp (x * Real.cos t) * (Real.sin t) ^ 2) := by
  simpa only [I, Nat.cast_one, one_mul, mul_left_comm] using
    congrArg (fun y : ℝ => (1 / Real.pi) * y) (integral_exp_cos_eq_mul_integral_sin_sq x)

theorem hasDerivAt_I_one (x : ℝ) :
    HasDerivAt (I 1) ((1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
      Real.exp (x * Real.cos t) * (Real.cos t) ^ 2) x := by
  simpa only [Nat.cast_one, one_mul, mul_assoc, ← pow_two] using hasDerivAt_I 1 x

private theorem integral_exp_squares (x : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos t) * (Real.sin t) ^ 2) +
      (∫ t in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos t) * (Real.cos t) ^ 2) =
      ∫ t in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos t) := by
  exact (intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t : ℝ =>
      Real.exp (x * Real.cos t) * (Real.sin t) ^ 2)).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous (fun t : ℝ =>
      Real.exp (x * Real.cos t) * (Real.cos t) ^ 2)).intervalIntegrable 0 Real.pi)).symm.trans
    (intervalIntegral.integral_congr fun t _ => by
      rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one])

theorem I_one_add_mul_deriv_I_one (x : ℝ) :
    I 1 x + x * deriv (I 1) x = x * I 0 x := by
  rw [(hasDerivAt_I_one x).deriv, I_one_eq_mul_integral_sin_sq, I]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  rw [← mul_add, ← mul_add, integral_exp_squares]

theorem hasDerivAt_mul_I_one (x : ℝ) :
    HasDerivAt (fun z : ℝ => z * I 1 z) (x * I 0 x) x := by
  simpa only [Pi.mul_def, id_eq, one_mul, I_one_add_mul_deriv_I_one] using
    (hasDerivAt_id x).mul (hasDerivAt_I_one x).differentiableAt.hasDerivAt

end GiantVortex.ModifiedBessel
end
