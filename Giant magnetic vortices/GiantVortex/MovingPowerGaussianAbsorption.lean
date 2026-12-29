module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Polynomial losses at moving positive-power Gaussian scales. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.GaussianPolynomialAbsorption

/-- Any fixed real power is dominated by an exponential of a positive power. -/
theorem tendsto_rpow_mul_exp_neg_rpow (k : ℝ) {c γ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) :
    Tendsto (fun R : ℝ => R ^ k * Real.exp (-c * R ^ γ)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / γ) c hc).comp
    (tendsto_rpow_atTop hγ)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hcancel : γ * (k / γ) = k := by field_simp
  simp only [Function.comp_apply, ← Real.rpow_mul hR, hcancel]

/-- A positive gap in the exponential rate eventually absorbs any fixed
polynomial factor and prefactor. The conclusion has unit prefactor. -/
theorem eventually_rpow_gaussian_absorption (A k : ℝ) {c d γ : ℝ}
    (hdc : d < c) (hγ : 0 < γ) :
    ∀ᶠ R : ℝ in atTop,
      A * R ^ k * Real.exp (-c * R ^ γ) ≤ Real.exp (-d * R ^ γ) := by
  have ht := (tendsto_rpow_mul_exp_neg_rpow k (sub_pos.mpr hdc) hγ).const_mul A
  filter_upwards [ht.eventually_lt_const (by simp : A * 0 < (1 : ℝ))] with R hR
  have hsplit : Real.exp (-c * R ^ γ) =
      Real.exp (-(c - d) * R ^ γ) * Real.exp (-d * R ^ γ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [hsplit, mul_assoc, one_mul] using
    mul_le_mul_of_nonneg_right hR.le (Real.exp_pos (-d * R ^ γ)).le

/-- The same absorption at the square of any positive-power moving radius. -/
theorem eventually_moving_gaussian_absorption (A k : ℝ) {c d α : ℝ}
    (hdc : d < c) (hα : 0 < α) :
    ∀ᶠ R : ℝ in atTop,
      A * R ^ k * Real.exp (-c * (R ^ α) ^ 2) ≤ Real.exp (-d * (R ^ α) ^ 2) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_rpow_gaussian_absorption A k hdc (mul_pos hα (by norm_num : (0 : ℝ) < 2))]
    with R hR h
  simpa only [Real.rpow_mul hR, Real.rpow_two] using h

end GiantVortex.GaussianPolynomialAbsorption
end
