module

public import GiantVortex.RadialFrobeniusConvergence
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The everywhere convergent regular-factor series. -/

public section
open scoped ENNReal
namespace GiantVortex.RadialFrobenius

theorem coefficient_radius_eq_top (n : ℕ) (a b : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ (coefficient n a b)).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
    Real.norm_eq_abs, NNReal.abs_eq] using
    summable_norm_coefficient_mul_pow n a b (r : ℝ)

@[expose] noncomputable def regularFactor (n : ℕ) (a b x : ℝ) : ℝ :=
  ∑' k, coefficient n a b k * x ^ k

theorem regularFactor_hasFPowerSeries (n : ℕ) (a b : ℝ) :
    HasFPowerSeriesOnBall (regularFactor n a b)
      (FormalMultilinearSeries.ofScalars ℝ (coefficient n a b)) 0 ⊤ := by
  have h := (FormalMultilinearSeries.ofScalars ℝ (coefficient n a b)).hasFPowerSeriesOnBall
    (by rw [coefficient_radius_eq_top]; exact ENNReal.zero_lt_top)
  have hf : (FormalMultilinearSeries.ofScalars ℝ (coefficient n a b)).sum =
      regularFactor n a b := by
    funext x
    exact FormalMultilinearSeries.ofScalars_sum_eq (coefficient n a b) x
  simpa only [hf, coefficient_radius_eq_top] using h

theorem regularFactor_analytic (n : ℕ) (a b : ℝ) :
    AnalyticOnNhd ℝ (regularFactor n a b) Set.univ := by
  simpa only [Metric.eball_top] using (regularFactor_hasFPowerSeries n a b).analyticOnNhd

theorem regularFactor_zero (n : ℕ) (a b : ℝ) : regularFactor n a b 0 = 1 := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul,
    mul_one, coefficient_zero] using
    ((regularFactor_hasFPowerSeries n a b).coeff_zero (fun _ => 0)).symm

end GiantVortex.RadialFrobenius
end
