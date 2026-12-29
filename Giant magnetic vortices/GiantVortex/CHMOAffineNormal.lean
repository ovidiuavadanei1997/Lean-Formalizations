module

public import GiantVortex.CHMONormalEndpoint
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite affine magnetic intercept from actual curvature decay

The improper FTC first bounds the deviation of the derivative from its
proved limit. That deviation is genuinely integrable, so the finite-interval
primitive converges to an actual improper integral. The CHMO wrapper derives
the required curvature bound from the checked normal-end estimates.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace GiantVortex.CHMO

private theorem integrableOn_Ioi_of_exp_bound {g : ℝ → ℝ} {a C r : ℝ}
    (hr : 0 < r) (hg : Continuous g)
    (hb : ∀ x ≥ a, |g x| ≤ C * Real.exp (-r * x)) : IntegrableOn g (Ioi a) := by
  have hdom := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) a).const_mul C
  apply hdom.mono' hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx.le

/-- The actual improper FTC and exponential comparison bound the derivative
deviation. Tail integrability is derived from the curvature estimate. -/
theorem derivative_deviation_exp_bound {f : ℝ → ℝ} {a C r h : ℝ}
    (hr : 0 < r) (hf : ContDiff ℝ 2 f) (hlim : Tendsto (deriv f) atTop (𝓝 h))
    (hb : ∀ x ≥ a, |deriv (deriv f) x| ≤ C * Real.exp (-r * x)) :
    ∀ x ≥ a, |deriv f x - h| ≤ (C / r) * Real.exp (-r * x) := by
  have hf₁ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hc : Continuous (deriv (deriv f)) := hf₁.continuous_deriv_one
  intro x hx
  have hint : IntegrableOn (deriv (deriv f)) (Ioi x) :=
    integrableOn_Ioi_of_exp_bound hr hc (fun t ht => hb t (hx.trans ht))
  have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (-r * t)) (Ioi x) := by
    simpa only [IntegrableOn] using
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) x).const_mul C
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => (hf.differentiable_deriv_two t).hasDerivAt) hint hlim
  calc
    |deriv f x - h| = ‖∫ t : ℝ in Ioi x, deriv (deriv f) t‖ := by
      rw [hFTC, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ ∫ t : ℝ in Ioi x, ‖deriv (deriv f) t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi x, C * Real.exp (-r * t) := by
      apply setIntegral_mono_on hint.norm hdom measurableSet_Ioi
      intro t ht
      rw [Real.norm_eq_abs]
      exact hb t (hx.trans ht.le)
    _ = (C / r) * Real.exp (-r * x) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- Actual exponential curvature decay and a proved slope limit imply a
finite affine intercept. No affine endpoint is an input. The witness is an
explicit finite improper integral of the derivative deviation. -/
theorem exists_affine_limit_of_exp_second_deriv_bound {f : ℝ → ℝ} {a C r h : ℝ}
    (hr : 0 < r) (hf : ContDiff ℝ 2 f) (hlim : Tendsto (deriv f) atTop (𝓝 h))
    (hb : ∀ x ≥ a, |deriv (deriv f) x| ≤ C * Real.exp (-r * x)) :
    ∃ c : ℝ, Tendsto (fun x => f x - h * x) atTop (𝓝 c) := by
  let g : ℝ → ℝ := fun x => deriv f x - h
  have hgcont : Continuous g := hf.differentiable_deriv_two.continuous.sub continuous_const
  have hgint : IntegrableOn g (Ioi a) :=
    integrableOn_Ioi_of_exp_bound hr hgcont (derivative_deviation_exp_bound hr hf hlim hb)
  have hd (x : ℝ) : HasDerivAt (fun t => f t - h * t) (g x) x := by
    simpa only [g, id_eq, mul_one] using
      ((hf.differentiable (by decide) x).hasDerivAt.fun_sub ((hasDerivAt_id x).const_mul h))
  have hrep (x : ℝ) : f x - h * x = (f a - h * a) + ∫ t in a..x, g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hgcont.intervalIntegrable a x)]
    ring
  refine ⟨(f a - h * a) + ∫ t : ℝ in Ioi a, g t, ?_⟩
  have ht := (intervalIntegral_tendsto_integral_Ioi a hgint tendsto_id).const_add (f a - h * a)
  apply ht.congr'
  exact Eventually.of_forall fun x => by simpa only [id_eq] using (hrep x).symm

/-- The actual gauge acceleration has an integrable exponential upper bound
deduced from the supplied global germ and its proved coarse normal decay. -/
theorem gauge_second_deriv_exp_bound_of_global_monotone_leftGerm {κ X F G : ℝ}
    (α : Ioo (0 : ℝ) 2) (hκ : 0 < κ) {Ψ A : ℝ → ℝ}
    (hg : IsLeftGerm κ X α F G Ψ A)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hs : ∀ x, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x) :
    ∃ a D : ℝ, 0 ≤ a ∧ 0 ≤ D ∧ ∀ x ≥ a,
      |deriv (deriv A) x| ≤ D * Real.exp (-5 * x) := by
  obtain ⟨a, C, B, ha, _, hB, hb⟩ := coarse_decay_of_global_monotone_leftGerm α hκ hg hode hs
  refine ⟨a, C ^ 2 * B, ha, mul_nonneg (sq_nonneg _) hB, ?_⟩
  intro x hx
  rw [(hode x).2, abs_of_pos (mul_pos (sq_pos_of_pos (hs x).1) (hs x).2.2.2.1)]
  have hsq : Ψ x ^ 2 ≤ (C * Real.exp (-3 * x)) ^ 2 :=
    pow_le_pow_left₀ (hs x).1.le (hb x hx).1 2
  calc
    Ψ x ^ 2 * A x ≤ (C * Real.exp (-3 * x)) ^ 2 * (B * Real.exp x) :=
      mul_le_mul hsq (hb x hx).2.1 (hs x).2.2.2.1.le (sq_nonneg _)
    _ = (C ^ 2 * B) * Real.exp (-5 * x) := by
      have he : Real.exp (-3 * x) ^ 2 * Real.exp x = Real.exp (-5 * x) := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (C ^ 2 * B) * (Real.exp (-3 * x) ^ 2 * Real.exp x) := by ring
        _ = _ := by rw [he]

/-- The same supplied global monotone CHMO pair has a finite affine magnetic
intercept. Its slope is obtained from the checked endpoint theorem, and its
intercept is obtained by actual integrability and FTC. -/
theorem exists_affine_normal_intercept_of_global_monotone_leftGerm {κ X F G : ℝ}
    (α : Ioo (0 : ℝ) 2) (hκ : 0 < κ) {Ψ A : ℝ → ℝ}
    (hg : IsLeftGerm κ X α F G Ψ A)
    (hode : ∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hs : ∀ x, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x) :
    ∃ c : ℝ, Tendsto (fun x => A x - x / Real.sqrt 2) atTop (𝓝 c) := by
  have hslope := (normal_endpoints_of_global_monotone_leftGerm α hκ hg hode hs).2.2
  obtain ⟨a, D, _, _, hb⟩ := gauge_second_deriv_exp_bound_of_global_monotone_leftGerm α hκ hg hode hs
  obtain ⟨c, hc⟩ := exists_affine_limit_of_exp_second_deriv_bound
    (by norm_num : (0 : ℝ) < 5) hg.gauge_regular hslope hb
  refine ⟨c, ?_⟩
  convert hc using 1
  funext x
  ring

end GiantVortex.CHMO

end
