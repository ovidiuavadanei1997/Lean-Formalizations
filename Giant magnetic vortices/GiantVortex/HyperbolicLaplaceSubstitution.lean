module

public import GiantVortex.HyperbolicLaplaceMoments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change of variable for the first hyperbolic Laplace moment.
It supplies the small-argument normalization without assuming Bessel
asymptotics. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.HyperbolicLaplace

theorem exp_neg_sqrt_sq_add_sq_le (x t : ℝ) :
    Real.exp (-Real.sqrt (x ^ 2 + t ^ 2)) ≤ Real.exp (-t) := by
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_left (sq_nonneg x))))

theorem integrable_exp_neg_sqrt_sq_add_sq (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-Real.sqrt (x ^ 2 + t ^ 2))) (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop)
    (Eventually.of_forall (fun t => ?_))
  simpa only [Real.norm_eq_abs, Real.abs_exp] using exp_neg_sqrt_sq_add_sq_le x t

theorem sqrt_sq_add_mul_sinh_sq {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    Real.sqrt (x ^ 2 + (x * Real.sinh t) ^ 2) = x * Real.cosh t := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity)
    (mul_nonneg hx (Real.cosh_pos t).le)).mpr
  rw [mul_pow, mul_pow, Real.cosh_sq, mul_add, mul_one, add_comm]

theorem tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  exact tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht => Real.self_le_sinh_iff.mpr ht))
    tendsto_id

theorem first_moment_substitution {x : ℝ} (hx : 0 < x) :
    x * (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t)) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-Real.sqrt (x ^ 2 + v ^ 2)) := by
  have hg : IntegrableOn (fun v : ℝ => Real.exp (-Real.sqrt (x ^ 2 + v ^ 2)))
      ((fun t : ℝ => x * Real.sinh t) '' Ici 0) := by
    refine (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrable_exp_neg_sqrt_sq_add_sq x)).mono_set ?_
    exact image_subset_iff.mpr (fun t ht =>
      mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr ht))
  have hchange := integral_comp_mul_deriv_Ioi
    (f := fun t : ℝ => x * Real.sinh t) (f' := fun t : ℝ => x * Real.cosh t)
    (g := fun v : ℝ => Real.exp (-Real.sqrt (x ^ 2 + v ^ 2))) (a := 0)
    (by fun_prop) (tendsto_sinh_atTop.const_mul_atTop hx)
    (fun t _ => ((Real.hasDerivAt_sinh t).const_mul x).hasDerivWithinAt)
    (by fun_prop) hg (by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [IntegrableOn, Function.comp_apply, sqrt_sq_add_mul_sinh_sq hx.le, pow_one,
        neg_mul, mul_assoc, mul_comm, mul_left_comm] using
        (integrable_cosh_pow_exp hx 1).const_mul x)
  simpa only [Function.comp_apply, sqrt_sq_add_mul_sinh_sq hx.le, Real.sinh_zero,
    mul_zero, neg_mul, mul_assoc, mul_comm, mul_left_comm, integral_const_mul] using hchange

end GiantVortex.HyperbolicLaplace
end
