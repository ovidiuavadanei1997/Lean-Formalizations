module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic bounds for the hyperbolic Laplace integrals defining modified
Bessel functions. No vortex equation or Bessel-function premise is used. -/

public section
open Set Filter MeasureTheory
namespace GiantVortex.HyperbolicLaplace

theorem quadratic_le_cosh {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have hs : t / 2 ≤ Real.sinh (t / 2) := Real.self_le_sinh_iff.mpr (by positivity)
  have hc := Real.cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at hc
  nlinarith only [Real.cosh_sq (t / 2),
    mul_self_le_mul_self (by positivity : 0 ≤ t / 2) hs, hc]

theorem cosh_le_exp_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh t ≤ Real.exp t := by
  linarith only [Real.cosh_add_sinh t, Real.sinh_nonneg_iff.mpr ht]

theorem exp_cosh_mul_exp_le {x a t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hlarge : 2 * (a + 1) ≤ x * t) :
    Real.exp (-x * Real.cosh t) * Real.exp (a * t) ≤ Real.exp (-t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (quadratic_le_cosh ht) hx.le,
    mul_le_mul_of_nonneg_right hlarge ht, hx]

theorem integrable_exp_cosh_mul_exp {x : ℝ} (hx : 0 < x) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.exp (a * t))
      (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (b := 1) zero_lt_one (by fun_prop)
    (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (max 0 (2 * (a + 1) / x))] with t ht
  simpa only [norm_mul, Real.norm_eq_abs, Real.abs_exp, one_mul, neg_one_mul] using
    exp_cosh_mul_exp_le hx ((le_max_left _ _).trans ht)
      (((div_le_iff₀ hx).mp ((le_max_right _ _).trans ht)).trans_eq (mul_comm t x))

theorem integrable_exp_cosh_mul_cosh {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν * t))
      (Ioi 0) := by
  refine IntegrableOn.congr_fun (((integrable_exp_cosh_mul_exp hx ν).add
    (integrable_exp_cosh_mul_exp hx (-ν))).div_const 2)
      (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Real.cosh_eq, neg_mul]
  ring

end GiantVortex.HyperbolicLaplace
end
