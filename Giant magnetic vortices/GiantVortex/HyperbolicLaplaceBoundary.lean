module

public import GiantVortex.HyperbolicLaplaceCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Boundary identities for the hyperbolic Laplace integrals. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.HyperbolicLaplace

theorem hasDerivAt_sinh_integrand (x t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-x * Real.cosh s) * Real.sinh s)
      (Real.cosh t * Real.exp (-x * Real.cosh t) -
        x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) +
        x * Real.exp (-x * Real.cosh t)) t := by
  convert (((Real.hasDerivAt_cosh t).const_mul (-x)).exp.mul
    (Real.hasDerivAt_sinh t)) using 1
  nlinarith only [congrArg (fun q : ℝ => x * Real.exp (-x * Real.cosh t) * q)
    (Real.cosh_sq t)]

theorem tendsto_sinh_integrand {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.sinh t)
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (max 0 (4 / x))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr ht0))]
  exact (mul_le_mul_of_nonneg_left
    ((Real.sinh_lt_cosh t).le.trans (cosh_le_exp_nonneg ht0))
    (Real.exp_pos _).le).trans (by
      simpa only [one_mul] using exp_cosh_mul_exp_le (a := 1) hx ht0
        (by simpa only [show (2 : ℝ) * (1 + 1) = 4 by norm_num] using
          (((div_le_iff₀ hx).mp ((le_max_right _ _).trans ht)).trans_eq (mul_comm t x))))

theorem moment_recurrence {x : ℝ} (hx : 0 < x) :
    x * (∫ t in Ioi (0 : ℝ), Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) =
      (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t)) +
        x * (∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t)) := by
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrable_cosh_pow_exp hx 0
  have h1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-x * Real.cosh t))
      (Ioi 0) := by simpa only [pow_one] using integrable_cosh_pow_exp hx 1
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (_ : t ∈ Ici (0 : ℝ)) => hasDerivAt_sinh_integrand x t)
    ((h1.sub ((integrable_cosh_pow_exp hx 2).const_mul x)).add (h0.const_mul x))
    (tendsto_sinh_integrand hx)
  rw [integral_add
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t : ℝ => Real.cosh t * Real.exp (-x * Real.cosh t) -
      x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)))
    (Integrable.sub h1 ((integrable_cosh_pow_exp hx 2).const_mul x))
    (h0.const_mul x)] at hFTC
  rw [integral_sub h1 ((integrable_cosh_pow_exp hx 2).const_mul x),
    integral_const_mul, integral_const_mul, Real.sinh_zero, mul_zero, sub_zero] at hFTC
  linarith only [hFTC]

end GiantVortex.HyperbolicLaplace
end
