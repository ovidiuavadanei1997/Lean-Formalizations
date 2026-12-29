module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Elementary damping estimates for finite linear initial-value problems.
These are ordinary analytic helpers, not a definition of a Weber mode. -/

public section

open Real Set MeasureTheory

namespace GiantVortex.PrivateFiniteLinearKernel

theorem integral_exp_affine (a t M : ℝ) (hM : 0 < M) :
    (∫ s : ℝ in a..t, Real.exp (M * (s - a))) =
      (Real.exp (M * (t - a)) - 1) / M := by
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_comp_mul_sub Real.exp (ne_of_gt hM),
    integral_exp]
  simp only [sub_self, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]

theorem damped_integral_exp_affine (a t M : ℝ) (hM : 0 < M) :
    Real.exp (-(M * (t - a))) *
      (∫ s : ℝ in a..t, Real.exp (M * (s - a))) =
      (1 - Real.exp (-(M * (t - a)))) / M := by
  rw [integral_exp_affine a t M hM, ← mul_div_assoc, mul_sub,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem damped_integral_exp_affine_le (a t M : ℝ) (hM : 0 < M) :
    Real.exp (-(M * (t - a))) *
      (∫ s : ℝ in a..t, Real.exp (M * (s - a))) ≤ 1 / M := by
  rw [damped_integral_exp_affine a t M hM]
  exact div_le_div_of_nonneg_right
    (sub_le_self 1 (Real.exp_pos _).le) hM.le

end GiantVortex.PrivateFiniteLinearKernel

end
