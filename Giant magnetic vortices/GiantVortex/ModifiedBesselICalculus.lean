module

public import GiantVortex.ModifiedBesselIntegralI
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FunProp

/-! Compact-integral calculus for the literal modified Bessel I functions. -/

noncomputable section
public section
open MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

theorem intervalIntegrable_exp_cos_moment (ν k : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k)
      volume 0 Real.pi := by
  exact (by fun_prop : Continuous (fun t : ℝ =>
    Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k)).intervalIntegrable _ _

theorem hasDerivAt_exp_cos_moment (ν k : ℕ) (t x : ℝ) :
    HasDerivAt (fun z : ℝ =>
      Real.exp (z * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k)
      (Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ (k + 1)) x := by
  simpa only [id_eq, pow_succ, one_mul, mul_assoc, mul_left_comm, mul_comm] using
    ((((hasDerivAt_id x).mul_const (Real.cos t)).exp).mul_const
    (Real.cos ((ν : ℝ) * t))).mul_const ((Real.cos t) ^ k)

theorem exp_mul_cos_le_exp_abs (x t : ℝ) :
    Real.exp (x * Real.cos t) ≤ Real.exp |x| := by
  exact Real.exp_le_exp.mpr ((le_abs_self (x * Real.cos t)).trans
    ((abs_mul x (Real.cos t)).trans_le (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg x))))

theorem norm_exp_cos_moment_le (ν k : ℕ) (x t : ℝ) :
    ‖Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k‖ ≤
      Real.exp |x| := by
  simpa only [mul_one] using norm_mul_le_of_le
    (norm_mul_le_of_le
      (show ‖Real.exp (x * Real.cos t)‖ ≤ Real.exp |x| by
        simpa only [Real.norm_eq_abs, Real.abs_exp] using exp_mul_cos_le_exp_abs x t)
      (show ‖Real.cos ((ν : ℝ) * t)‖ ≤ (1 : ℝ) by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one ((ν : ℝ) * t)))
    ((norm_pow_le (Real.cos t) k).trans (pow_le_one₀ (norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one t)))

theorem hasDerivAt_integral_exp_cos_moment (ν k : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..Real.pi,
      Real.exp (z * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k)
      (∫ t in (0 : ℝ)..Real.pi,
        Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ (k + 1)) x := by
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioc 0 Real.pi))
      (F := fun z t : ℝ => Real.exp (z * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k)
      (F' := fun z t : ℝ => Real.exp (z * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ (k + 1))
      (bound := fun _ => Real.exp (|x| + 1))
      (Metric.ball_mem_nhds x zero_lt_one) ?_
      (intervalIntegrable_exp_cos_moment ν k x).1 ?_ ?_ (intervalIntegrable_const).1 ?_).2
  case refine_3 =>
    exact Filter.Eventually.of_forall fun t z hz =>
      (norm_exp_cos_moment_le ν (k + 1) z t).trans (Real.exp_le_exp.mpr (by
        simpa only [Real.norm_eq_abs] using
          norm_le_norm_add_const_of_dist_le (Metric.mem_ball.mp hz).le))
  case refine_1 =>
    exact Filter.Eventually.of_forall fun z =>
      (by fun_prop : Continuous (fun t : ℝ =>
        Real.exp (z * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k)).aestronglyMeasurable
  case refine_2 =>
    exact (by fun_prop : Continuous (fun t : ℝ =>
      Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ (k + 1))).aestronglyMeasurable
  case refine_4 =>
    exact Filter.Eventually.of_forall fun t z _ => hasDerivAt_exp_cos_moment ν k t z

theorem intervalIntegrable_I_integrand (ν : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t)) volume 0 Real.pi := by
  simpa only [pow_zero, mul_one] using intervalIntegrable_exp_cos_moment ν 0 x

theorem hasDerivAt_I (ν : ℕ) (x : ℝ) :
    HasDerivAt (I ν)
      ((1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * Real.cos t) x := by
  change HasDerivAt (fun z : ℝ => (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
    Real.exp (z * Real.cos t) * Real.cos ((ν : ℝ) * t)) _ x
  simpa only [pow_zero, mul_one, Nat.zero_add, pow_one] using
    (hasDerivAt_integral_exp_cos_moment ν 0 x).const_mul (1 / Real.pi)

end GiantVortex.ModifiedBessel
end
