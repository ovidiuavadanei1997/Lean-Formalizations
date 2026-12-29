module

public import GiantVortex.RadialFrobeniusSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import GiantVortex.ScalarPowerSeriesDerivative

/-! Smoothness and the initial value and derivative of the regular Frobenius factor. -/

public section
namespace GiantVortex.RadialFrobenius

theorem regularFactor_contDiff (n : ℕ) (a b : ℝ) :
    ContDiff ℝ ⊤ (regularFactor n a b) :=
  (regularFactor_analytic n a b).contDiff

theorem regularFactor_hasDerivAt (n : ℕ) (a b x : ℝ) :
    HasDerivAt (regularFactor n a b) (deriv (regularFactor n a b) x) x :=
  ((regularFactor_analytic n a b x (Set.mem_univ x)).differentiableAt).hasDerivAt

theorem regularFactor_deriv_hasDerivAt (n : ℕ) (a b x : ℝ) :
    HasDerivAt (deriv (regularFactor n a b))
      (deriv (deriv (regularFactor n a b)) x) x := by
  have h := ScalarPowerSeries.hasFPowerSeries_deriv (regularFactor_hasFPowerSeries n a b)
  have ha : AnalyticOnNhd ℝ (deriv (regularFactor n a b)) Set.univ := by
    simpa only [Metric.eball_top] using h.analyticOnNhd
  exact (ha x (Set.mem_univ x)).differentiableAt.hasDerivAt

theorem regularFactor_deriv_zero (n : ℕ) (a b : ℝ) :
    deriv (regularFactor n a b) 0 = a / ((n : ℝ) + 1) := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul,
    mul_one, Nat.cast_zero, zero_add, one_mul, coefficient_one] using
    ((ScalarPowerSeries.hasFPowerSeries_deriv
      (regularFactor_hasFPowerSeries n a b)).coeff_zero (fun _ => 0)).symm

end GiantVortex.RadialFrobenius
end
