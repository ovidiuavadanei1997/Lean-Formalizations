module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Factorization of the homogeneous Jacobi equation. The negative derivative
of the manuscript boundary term is the sum of the two linearized squares. -/
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.BPS

theorem finite_factorization (f g x z : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hb : ∀ t, deriv f t = g t * f t ∧ deriv g t = f t ^ 2 - 1)
    (hx : ContDiff ℝ 2 x) (hz : ContDiff ℝ 2 z)
    (hxx : ∀ t, deriv (deriv x) t =
      (g t ^ 2 + (3 * f t ^ 2 - 1)) * x t + 2 * g t * f t * z t)
    (hzz : ∀ t, deriv (deriv z) t =
      4 * g t * f t * x t + 2 * f t ^ 2 * z t) :
    let B := fun t => g t * x t ^ 2 + 2 * f t * x t * z t -
      x t * deriv x t - (1 / 2 : ℝ) * (z t * deriv z t)
    let Q := fun t => (deriv x t - g t * x t - f t * z t) ^ 2 +
      (1 / 2 : ℝ) * (deriv z t - 2 * f t * x t) ^ 2
    Continuous Q ∧ ∀ a b : ℝ, (∫ t in a..b, Q t) = B a - B b := by
  intro B Q
  have hc : Continuous Q := by
    have hu := hx.differentiable_deriv_two.continuous
    have hv := hz.differentiable_deriv_two.continuous
    exact (((hu.sub (hg.continuous.mul hx.continuous)).sub
      (hf.continuous.mul hz.continuous)).pow 2).add
      (continuous_const.mul ((hv.sub
        ((continuous_const.mul hf.continuous).mul hx.continuous)).pow 2))
  refine ⟨hc, fun a b => ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun s => -B s) (Q t) t := by
    have dx := (hx.differentiable (by norm_num) t).hasDerivAt
    have dz := (hz.differentiable (by norm_num) t).hasDerivAt
    have df := (hf t).hasDerivAt
    have dg := (hg t).hasDerivAt
    have du := (hx.differentiable_deriv_two t).hasDerivAt
    have dv := (hz.differentiable_deriv_two t).hasDerivAt
    rw [(hb t).1] at df
    rw [(hb t).2] at dg
    rw [hxx t] at du
    rw [hzz t] at dv
    have h := ((((dg.mul (dx.pow 2)).add (((df.const_mul 2).mul dx).mul dz)).sub
      (dx.mul du)).sub ((dz.mul dv).const_mul (1 / 2 : ℝ))).neg
    convert h using 1
    simp only [Q, Pi.pow_apply, Pi.mul_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable a b)]
  ring

/-- Nonnegative integrand with zero boundary limits. Integrability is
established from the finite-interval identity before using the integral. -/
theorem whole_line_factorization {Q B : ℝ → ℝ} (hc : Continuous Q)
    (hQ : ∀ t, 0 ≤ Q t)
    (hfinite : ∀ a b : ℝ, (∫ t in a..b, Q t) = B a - B b)
    (hl : Tendsto B atBot (𝓝 0)) (hr : Tendsto B atTop (𝓝 0)) :
    Integrable Q ∧ (∫ t, Q t) = 0 ∧ ∀ t, Q t = 0 := by
  have hcut : Tendsto (fun r : ℝ => ∫ t in -r..r, Q t) atTop (𝓝 0) := by
    simp_rw [hfinite]
    simpa only [Function.comp_def, sub_zero] using
      (hl.comp tendsto_neg_atTop_atBot).sub hr
  have hi : Integrable Q := by
    refine integrable_of_intervalIntegral_norm_tendsto 0
      (fun r => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (hQ _)] using hcut
  have he : (∫ t, Q t) = 0 := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) hcut
  refine ⟨hi, he, fun t => ?_⟩
  by_contra ht
  exact (ne_of_gt (integral_pos_of_integrable_nonneg_nonzero hc hi hQ ht)) he

end GiantVortex.BPS
end
