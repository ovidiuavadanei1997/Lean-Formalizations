module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import GiantVortex.GroundCutoffForms
import GiantVortex.GroundCutoffScale
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Positivity

/-! Localize the positive representation to arbitrary fixed intervals.
No integrability or bound on the positive solution is needed. -/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace GiantVortex.GroundCutoff

private noncomputable def density (p q c v w : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * p x ^ 2 * deriv (v / p) x ^ 2 + q x ^ 2 * deriv (w / q) x ^ 2 +
    c x * p x * q x * (v x / p x - w x / q x) ^ 2

private theorem density_nonneg {p q c : ℝ → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hc : ∀ x, 0 < c x)
    (v w : ℝ → ℝ) (x : ℝ) : 0 ≤ density p q c v w x := by
  have hcpq := mul_pos (mul_pos (hc x) (hp x)) (hq x)
  unfold density
  positivity

private theorem density_local {χ : ℝ → ℝ} {x : ℝ} (hχ : χ =ᶠ[𝓝 x] fun _ => 1)
    (p q c v w : ℝ → ℝ) :
    density p q c v w x = density p q c (χ * v) (χ * w) x := by
  have he (f g : ℝ → ℝ) : (χ * f) / g =ᶠ[𝓝 x] f / g := by
    filter_upwards [hχ] with t ht
    simp only [Pi.div_apply, Pi.mul_apply, ht, one_mul]
  unfold density
  rw [(he v p).deriv_eq, (he w q).deriv_eq]
  simp only [Pi.mul_apply, hχ.eq_of_nhds, one_mul]

private theorem interval_estimate {p q A B c v w χ : ℝ → ℝ} {M a b T : ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hp' : ∀ x, 0 < p x) (hq' : ∀ x, 0 < q x) (hc : Continuous c) (hc' : ∀ x, 0 < c x)
    (hground : ∀ x, 2 * deriv (deriv p) x = A x * p x - c x * q x ∧
      deriv (deriv q) x = B x * q x - c x * p x)
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hjacobi : ∀ x, 2 * deriv (deriv v) x = A x * v x - c x * w x ∧
      deriv (deriv w) x = B x * w x - c x * v x)
    (hM : ∀ x, |v x| ≤ M ∧ |w x| ≤ M)
    (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) (hone : ∀ x, |x| ≤ 1 → χ x = 1)
    (hab : a ≤ b) (hT : max |a| |b| < T) :
    (∫ x in a..b, density p q c v w x) ≤ 3 * (∫ x, deriv χ x ^ 2) * M ^ 2 / T := by
  have hT' : 0 < T := lt_of_le_of_lt ((abs_nonneg a).trans (le_max_left _ _)) hT
  let f : ℝ → ℝ := fun y => χ (y / T)
  obtain ⟨hf, hfs, hfo⟩ := scale_cutoff hχ hs hone hT'
  have heq : EqOn (density p q c v w) (density p q c (f * v) (f * w)) (Ioc a b) := by
    intro x hx
    have hxa := (abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hT)).1
    have hxb := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hT)).2
    exact density_local (hfo x (abs_lt.mpr ⟨hxa.trans hx.1, hx.2.trans_lt hxb⟩)) p q c v w
  have hvf : ContDiff ℝ 1 (f * v) := hf.mul (hv.of_le (by decide))
  have hwf : ContDiff ℝ 1 (f * w) := hf.mul (hw.of_le (by decide))
  obtain ⟨hi, hrep, _, _⟩ := positive_representation hp hq hp' hq' hc hc' hground
    hvf hwf hfs.mul_right hfs.mul_right
  have htotal : (∫ x, density p q c (f * v) (f * w) x) =
      ∫ x, deriv f x ^ 2 * (2 * v x ^ 2 + w x ^ 2) :=
    hrep.symm.trans (cutoff_identity hv hw hjacobi hf hfs)
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc heq]
  calc
    _ ≤ ∫ x, density p q c (f * v) (f * w) x :=
      setIntegral_le_integral hi (Eventually.of_forall (density_nonneg hp' hq' hc' _ _))
    _ = _ := htotal
    _ ≤ _ := cutoff_bound hχ hs hone hT' hv.continuous hw.continuous hM

private theorem integral_vanishes {g d : ℝ → ℝ} {a b K : ℝ}
    (hg : Continuous g) (hd : Continuous d) (hg' : ∀ x, 0 ≤ g x)
    (hle : ∀ x, g x ≤ d x) (hab : a ≤ b)
    (hbound : ∀ᶠ T : ℝ in atTop, (∫ x in a..b, d x) ≤ K / T) :
    (∫ x in a..b, g x) = 0 := by
  apply le_antisymm _ (intervalIntegral.integral_nonneg hab fun x _ => hg' x)
  apply ge_of_tendsto (tendsto_id.const_div_atTop K)
  filter_upwards [hbound] with T hT
  exact (intervalIntegral.integral_mono_on hab (hg.intervalIntegrable a b)
    (hd.intervalIntegrable a b) (fun x _ => hle x)).trans hT

/-- On every fixed interval, each square has integral zero by comparison
with the same cutoff estimate as the scale tends to infinity. -/
theorem interval_squares_zero {p q A B c v w : ℝ → ℝ} {M : ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hp' : ∀ x, 0 < p x) (hq' : ∀ x, 0 < q x) (hc : Continuous c) (hc' : ∀ x, 0 < c x)
    (hground : ∀ x, 2 * deriv (deriv p) x = A x * p x - c x * q x ∧
      deriv (deriv q) x = B x * q x - c x * p x)
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hjacobi : ∀ x, 2 * deriv (deriv v) x = A x * v x - c x * w x ∧
      deriv (deriv w) x = B x * w x - c x * v x)
    (hM : ∀ x, |v x| ≤ M ∧ |w x| ≤ M) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, 2 * p x ^ 2 * deriv (v / p) x ^ 2) = 0 ∧
    (∫ x in a..b, q x ^ 2 * deriv (w / q) x ^ 2) = 0 ∧
    (∫ x in a..b, c x * p x * q x * (v x / p x - w x / q x) ^ 2) = 0 := by
  obtain ⟨χ, hχ, hs, _, _, hone⟩ := exists_cutoff
  have hb : ∀ᶠ T : ℝ in atTop, (∫ x in a..b, density p q c v w x) ≤
      3 * (∫ x, deriv χ x ^ 2) * M ^ 2 / T := by
    filter_upwards [eventually_gt_atTop (max |a| |b|)] with T hT
    exact interval_estimate hp hq hp' hq' hc hc' hground hv hw hjacobi hM
      (hχ.of_le (by simp)) hs hone hab hT
  have hr := hv.div hp (fun x => (hp' x).ne')
  have hs' := hw.div hq (fun x => (hq' x).ne')
  let F : ℝ → ℝ := fun x => 2 * p x ^ 2 * deriv (v / p) x ^ 2
  let G : ℝ → ℝ := fun x => q x ^ 2 * deriv (w / q) x ^ 2
  let H : ℝ → ℝ := fun x => c x * p x * q x * (v x / p x - w x / q x) ^ 2
  have hF : Continuous F :=
    (continuous_const.fun_mul (hp.continuous.fun_pow 2)).fun_mul
      ((hr.continuous_deriv (by decide)).fun_pow 2)
  have hG : Continuous G :=
    (hq.continuous.fun_pow 2).fun_mul ((hs'.continuous_deriv (by decide)).fun_pow 2)
  have hH : Continuous H :=
    ((hc.fun_mul hp.continuous).fun_mul hq.continuous).fun_mul
      ((hr.continuous.fun_sub hs'.continuous).fun_pow 2)
  have hF' (x : ℝ) : 0 ≤ F x := by unfold F; positivity
  have hG' (x : ℝ) : 0 ≤ G x := by unfold G; positivity
  have hH' (x : ℝ) : 0 ≤ H x :=
    mul_nonneg (mul_pos (mul_pos (hc' x) (hp' x)) (hq' x)).le (sq_nonneg _)
  have hd : Continuous (density p q c v w) := (hF.fun_add hG).fun_add hH
  refine ⟨integral_vanishes hF hd hF' ?_ hab hb, integral_vanishes hG hd hG' ?_ hab hb,
    integral_vanishes hH hd hH' ?_ hab hb⟩
  · intro x
    exact (le_add_of_nonneg_right (hG' x)).trans (le_add_of_nonneg_right (hH' x))
  · intro x
    exact (le_add_of_nonneg_left (hF' x)).trans (le_add_of_nonneg_right (hH' x))
  · intro x
    exact le_add_of_nonneg_left (add_nonneg (hF' x) (hG' x))

private theorem factor_zero {r f : ℝ → ℝ} {x : ℝ} (hr : Continuous r) (hf : Continuous f)
    (hr' : ∀ t, 0 < r t) (h : (∫ t in x..x + 1, r t * f t ^ 2) = 0) : f x = 0 := by
  by_contra hne
  have hx : x < x + 1 := lt_add_one x
  have hpos := intervalIntegral.integral_pos hx (hr.fun_mul (hf.fun_pow 2)).continuousOn
    (fun t _ => mul_nonneg (hr' t).le (sq_nonneg _))
    ⟨x, ⟨le_rfl, hx.le⟩, mul_pos (hr' x) (sq_pos_of_ne_zero hne)⟩
  exact hpos.ne' h

/-- Bounded solutions of the weighted system have one constant common
quotient by its positive solution, without endpoint assumptions. -/
theorem proportional {p q A B c v w : ℝ → ℝ} {M : ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hp' : ∀ x, 0 < p x) (hq' : ∀ x, 0 < q x) (hc : Continuous c) (hc' : ∀ x, 0 < c x)
    (hground : ∀ x, 2 * deriv (deriv p) x = A x * p x - c x * q x ∧
      deriv (deriv q) x = B x * q x - c x * p x)
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hjacobi : ∀ x, 2 * deriv (deriv v) x = A x * v x - c x * w x ∧
      deriv (deriv w) x = B x * w x - c x * v x)
    (hM : ∀ x, |v x| ≤ M ∧ |w x| ≤ M) :
    ∃ a : ℝ, ∀ x, v x = a * p x ∧ w x = a * q x := by
  have hr := hv.div hp (fun x => (hp' x).ne')
  have hs := hw.div hq (fun x => (hq' x).ne')
  have hzero (x : ℝ) :
      deriv (v / p) x = 0 ∧ deriv (w / q) x = 0 ∧ v x / p x = w x / q x := by
    obtain ⟨h₁, h₂, h₃⟩ := interval_squares_zero hp hq hp' hq' hc hc' hground hv hw hjacobi hM
      (lt_add_one x).le
    exact ⟨factor_zero (continuous_const.fun_mul (hp.continuous.fun_pow 2))
        (hr.continuous_deriv (by decide)) (fun t => mul_pos zero_lt_two (sq_pos_of_pos (hp' t))) h₁,
      factor_zero (hq.continuous.fun_pow 2) (hs.continuous_deriv (by decide))
        (fun t => sq_pos_of_pos (hq' t)) h₂,
      sub_eq_zero.mp (factor_zero (f := fun t => v t / p t - w t / q t)
        ((hc.fun_mul hp.continuous).fun_mul hq.continuous)
        (hr.continuous.fun_sub hs.continuous)
        (fun t => mul_pos (mul_pos (hc' t) (hp' t)) (hq' t)) h₃)⟩
  refine ⟨v 0 / p 0, fun x => ?_⟩
  have he₁ := is_const_of_deriv_eq_zero (hr.differentiable (by decide)) (fun t => (hzero t).1) x 0
  have he₂ := is_const_of_deriv_eq_zero (hs.differentiable (by decide)) (fun t => (hzero t).2.1) x 0
  exact ⟨(div_eq_iff (hp' x).ne').mp he₁,
    (div_eq_iff (hq' x).ne').mp (he₂.trans (hzero 0).2.2.symm)⟩

end GiantVortex.GroundCutoff

end
