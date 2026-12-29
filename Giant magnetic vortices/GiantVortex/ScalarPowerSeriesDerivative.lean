module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Differentiating real scalar power series on their actual convergence ball. -/

public section
open scoped ENNReal
namespace GiantVortex.ScalarPowerSeries

theorem derivSeries_eq (c : ℕ → ℝ) :
    (ContinuousLinearMap.apply ℝ ℝ 1).compFormalMultilinearSeries
        (FormalMultilinearSeries.ofScalars ℝ c).derivSeries =
      FormalMultilinearSeries.ofScalars ℝ (fun k => ((k : ℝ) + 1) * c (k + 1)) := by
  ext k
  change (FormalMultilinearSeries.ofScalars ℝ c).derivSeries.coeff k 1 =
    (FormalMultilinearSeries.ofScalars ℝ (fun k => ((k : ℝ) + 1) * c (k + 1))).coeff k
  simp only [FormalMultilinearSeries.derivSeries_coeff_one,
    FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem hasFPowerSeries_deriv {f : ℝ → ℝ} {c : ℕ → ℝ} {x : ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) x r) :
    HasFPowerSeriesOnBall (deriv f)
      (FormalMultilinearSeries.ofScalars ℝ (fun k => ((k : ℝ) + 1) * c (k + 1))) x r := by
  simpa only [derivSeries_eq, Function.comp_def, ContinuousLinearMap.apply_apply,
    fderiv_apply_one_eq_deriv] using
    (ContinuousLinearMap.apply ℝ ℝ 1).comp_hasFPowerSeriesOnBall h.fderiv

theorem hasSum_of_entire {f : ℝ → ℝ} {c : ℕ → ℝ}
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 ⊤) (x : ℝ) :
    HasSum (fun k => c k * x ^ k) (f x) := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    h.hasSum (show x ∈ Metric.eball (0 : ℝ) ⊤ by simp only [Metric.eball_top, Set.mem_univ])

theorem hasSum_succ_of_entire {f : ℝ → ℝ} {c : ℕ → ℝ}
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 ⊤) (x : ℝ) :
    HasSum (fun k => c (k + 1) * x ^ (k + 1)) (f x - c 0) := by
  simpa only [Finset.sum_range_one, pow_zero, mul_one] using
    (hasSum_nat_add_iff' 1).mpr (hasSum_of_entire h x)

end GiantVortex.ScalarPowerSeries
end
