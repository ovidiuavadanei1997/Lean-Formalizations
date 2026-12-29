module

public import GiantVortex.HyperbolicLaplaceSubstitution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Small-argument normalization of the first hyperbolic Laplace moment. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.HyperbolicLaplace

theorem tendsto_integral_exp_neg_sqrt_sq_add_sq :
    Tendsto (fun x : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-Real.sqrt (x ^ 2 + t ^ 2))) (𝓝 0) (𝓝 1) := by
  rw [← integral_exp_neg_Ioi_zero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => Real.exp (-t))
    (Eventually.of_forall (fun _ => by fun_prop)) ?_
    (integrableOn_exp_neg_Ioi 0) ?_
  · exact Eventually.of_forall (fun x => Eventually.of_forall (fun t => by
      simpa only [Real.norm_eq_abs, Real.abs_exp] using exp_neg_sqrt_sq_add_sq_le x t))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
      Real.sqrt_sq ht.le] using
      (show ContinuousAt (fun x : ℝ => Real.exp (-Real.sqrt (x ^ 2 + t ^ 2))) 0 by
        fun_prop).tendsto

theorem tendsto_mul_first_moment_zero :
    Tendsto (fun x : ℝ => x *
      ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t))
      (𝓝[>] 0) (𝓝 1) := by
  refine (tendsto_integral_exp_neg_sqrt_sq_add_sq.mono_left inf_le_left).congr' ?_
  exact eventually_mem_nhdsWithin.mono (fun x hx => (first_moment_substitution hx).symm)

end GiantVortex.HyperbolicLaplace
end
