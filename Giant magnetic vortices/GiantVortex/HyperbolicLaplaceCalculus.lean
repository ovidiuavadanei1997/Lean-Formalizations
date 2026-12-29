module

public import GiantVortex.HyperbolicLaplaceMoments
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! Differentiation of the convergent hyperbolic Laplace moments. The
unbundled integral functions are technical local representatives; all
assertions concern strictly positive arguments. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.HyperbolicLaplace

theorem hasDerivAt_integrand (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.cosh t ^ k * Real.exp (-z * Real.cosh t))
      (-(Real.cosh t ^ (k + 1) * Real.exp (-x * Real.cosh t))) x := by
  convert (((hasDerivAt_id x).neg.mul_const (Real.cosh t)).exp.const_mul
    (Real.cosh t ^ k)) using 1
  all_goals simp only [Pi.neg_apply, id_eq, pow_succ, neg_mul, one_mul, mul_neg]
  ring

theorem moment_mono_parameter (k : ℕ) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    Real.cosh t ^ k * Real.exp (-b * Real.cosh t) ≤
      Real.cosh t ^ k * Real.exp (-a * Real.cosh t) :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.cosh_pos t).le))
    (pow_nonneg (Real.cosh_pos t).le k)

theorem hasDerivAt_moment {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun z : ℝ =>
      ∫ t in Ioi (0 : ℝ), Real.cosh t ^ k * Real.exp (-z * Real.cosh t))
      (-(∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ (k + 1) * Real.exp (-x * Real.cosh t))) x := by
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2))
    (F := fun z t : ℝ => Real.cosh t ^ k * Real.exp (-z * Real.cosh t))
    (F' := fun z t : ℝ => -(Real.cosh t ^ (k + 1) * Real.exp (-z * Real.cosh t)))
    (bound := fun t : ℝ => Real.cosh t ^ (k + 1) * Real.exp (-(x / 2) * Real.cosh t))
    (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall (fun _ => by fun_prop))
    (integrable_cosh_pow_exp hx k) (by fun_prop) ?_
    (integrable_cosh_pow_exp (half_pos hx) (k + 1))
    (Eventually.of_forall (fun t z _ => hasDerivAt_integrand k t z))).2
  refine Eventually.of_forall (fun t z hz => ?_)
  simpa only [norm_neg, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos t), Real.abs_exp] using
    moment_mono_parameter (k + 1) hz.le t

end GiantVortex.HyperbolicLaplace
end
