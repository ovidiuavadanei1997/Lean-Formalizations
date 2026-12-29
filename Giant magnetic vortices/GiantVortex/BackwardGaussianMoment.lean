module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cubic forcing moment of the backward Gaussian kernel. -/

public section
open Set MeasureTheory
namespace GiantVortex

theorem backward_gaussian_cubic_moment {c s T : ℝ}
    (hc : 0 < c) (hs : 1 ≤ s) (hsT : s ≤ T) :
    (∫ t in s..T, (1 + t) ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2))) ≤
      (4 / c + 4 / c ^ 2) * (1 + s) ^ 2 := by
  let H : ℝ → ℝ := fun t => -(4 / c * t ^ 2 + 4 / c ^ 2) *
    Real.exp (-c * (t ^ 2 - s ^ 2))
  have hd : ∀ t : ℝ, HasDerivAt H (8 * t ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2))) t := by
    intro t
    have hh := (((((hasDerivAt_id t).pow 2).const_mul (4 / c)).add_const (4 / c ^ 2)).neg).mul
      (((((hasDerivAt_id t).pow 2).sub_const (s ^ 2)).const_mul (-c)).exp)
    simp only [id_eq, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hh
    convert hh using 1
    field_simp
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsT
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => 8 * t ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2))) by fun_prop).intervalIntegrable _ _)
  have h1 : (∫ t in s..T, (1 + t) ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2))) ≤
      ∫ t in s..T, 8 * t ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2)) := by
    apply intervalIntegral.integral_mono_on hsT
      ((show Continuous (fun t : ℝ => (1 + t) ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2))) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => 8 * t ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2))) by fun_prop).intervalIntegrable _ _)
    intro t ht
    have ht1 : 1 ≤ t := hs.trans ht.1
    have hp := pow_le_pow_left₀ (by linarith only [ht1] : 0 ≤ 1 + t)
      (by linarith only [ht1] : 1 + t ≤ 2 * t) 3
    have hh : (1 + t) ^ 3 ≤ 8 * t ^ 3 := by nlinarith only [hp]
    exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
  have hHT : H T ≤ 0 := by
    dsimp only [H]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hHs : H s = -(4 / c * s ^ 2 + 4 / c ^ 2) := by
    simp only [H, sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [hFTC, hHs] at h1
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hsq : s ^ 2 ≤ (1 + s) ^ 2 := by nlinarith only [hs0]
  have hsq1 : 1 ≤ (1 + s) ^ 2 := by nlinarith only [hs0, sq_nonneg s]
  have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 / c by positivity)
  have hq := mul_le_mul_of_nonneg_left hsq1 (show 0 ≤ 4 / c ^ 2 by positivity)
  nlinarith only [h1, hHT, hp, hq]

end GiantVortex
end
