module

public import GiantVortex.MovingPowerGaussianAbsorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation of the two moving overlap scales in the growing-mode error. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.CoreWKB

/-- The smaller quadratic moving scale is absorbed into any fixed positive
fraction of the larger one. -/
theorem eventually_moving_scale_separation {α αhat c C : ℝ}
    (hα : α < αhat) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, C * (R ^ α) ^ 2 ≤ c / 2 * (R ^ αhat) ^ 2 := by
  have hgap : 0 < αhat * 2 - α * 2 := by linarith only [hα]
  have ht := (tendsto_rpow_neg_atTop hgap).const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_lt_const
    (by simpa only [mul_zero] using half_pos hc)] with R hR hsmall
  have hratio : R ^ (-(αhat * 2 - α * 2)) = (R ^ α) ^ 2 / (R ^ αhat) ^ 2 := by
    have he : -(αhat * 2 - α * 2) = α * 2 - αhat * 2 := by ring
    rw [he, Real.rpow_sub hR, Real.rpow_mul hR.le, Real.rpow_mul hR.le, Real.rpow_two, Real.rpow_two]
  rw [hratio] at hsmall
  have hsmall' : (C * (R ^ α) ^ 2) / (R ^ αhat) ^ 2 < c / 2 := by
    simpa only [mul_div_assoc] using hsmall
  exact ((div_lt_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hR αhat))).mp hsmall').le

/-- The growing-mode error becomes arbitrarily small uniformly on the
smaller moving window, with an arbitrary fixed prefactor. -/
theorem eventually_two_scale_gaussian_small {α αhat c C H ε : ℝ}
    (hα : α < αhat) (hαhat : 0 < αhat) (hc : 0 < c) (hH : 0 ≤ H) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
      H * Real.exp (-c * (R ^ αhat) ^ 2 + C * (R ^ α) ^ 2) < ε := by
  have ht := (GaussianPolynomialAbsorption.tendsto_rpow_mul_exp_neg_rpow 0
    (half_pos hc) (mul_pos hαhat (by norm_num : (0 : ℝ) < 2))).const_mul H
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_moving_scale_separation (C := C) hα hc,
    ht.eventually_lt_const (by simpa only [mul_zero] using hε)] with R hR hsep hsmall
  have hdecay : H * Real.exp (-(c / 2) * (R ^ αhat) ^ 2) < ε := by
    simpa only [Real.rpow_zero, one_mul, Real.rpow_mul hR, Real.rpow_two] using hsmall
  calc
    _ ≤ H * Real.exp (-(c / 2) * (R ^ αhat) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsep])) hH
    _ < ε := hdecay

end GiantVortex.CoreWKB
end
