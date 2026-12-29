module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import GiantVortex.CHMOGaugePositivity
import GiantVortex.CHMOScalarPositivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict scalar monotonicity in the CHMO equations

These ordinary conditional helpers prove the escape obstruction in CHMO
Lemma 2.2 for actual positive profiles. A stationary point with nonnegative
scalar acceleration enters the increasing quadrant locally. A later compact
maximum, using the zero right endpoint and strict gauge increase, contradicts
the scalar ODE. This compact maximum supplies the global obstruction without
assuming a first-exit or invariant-region assertion.

The final strict derivative sign is deduced from the profile and gauge signs;
those input properties are separate source obligations, not new premises on
the public interface theorem. No third derivative is assumed or used.
The final assembly produces all qualitative signs from the raw classical
boundary-value data using the separately proved positivity and range results.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex.CHMOScalarMonotonicity

private theorem right_increase_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) :
    ∃ b : ℝ, x < b ∧ ∀ y ∈ Ioo x b, f x < f y := by
  have hsl : ∀ᶠ y in 𝓝[≠] x, 0 < slope f x y :=
    hf.tendsto_slope.eventually (eventually_gt_nhds hd)
  have hr : ∀ᶠ y in 𝓝[>] x, f x < f y := by
    filter_upwards [nhdsGT_le_nhdsNE x hsl, self_mem_nhdsWithin] with y hsy hy
    exact (slope_pos_iff_of_le hy.le).mp hsy
  obtain ⟨b, hb, hbf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  exact ⟨b, hb, fun y hy => hbf hy⟩

private theorem no_stationary_nonneg_acceleration
    (κ : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hΨpos : ∀ x : ℝ, 0 < Ψ x) (hApos : ∀ x : ℝ, 0 < A x)
    (hAprime : ∀ x : ℝ, 0 < deriv A x)
    (hode : ∀ x : ℝ, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hright : Tendsto Ψ atTop (𝓝 0))
    (x : ℝ) (hvzero : deriv Ψ x = 0) (hwzero : 0 ≤ Ψ x ^ 2 - 1 + A x ^ 2) : False := by
  let w : ℝ → ℝ := fun y => Ψ y ^ 2 - 1 + A y ^ 2
  have hwD : HasDerivAt w (2 * Ψ x * deriv Ψ x + 2 * A x * deriv A x) x := by
    have hD := (((hΨ.differentiable (by norm_num) x).hasDerivAt.pow 2).sub_const 1).add
      ((hA.differentiable (by norm_num) x).hasDerivAt.pow 2)
    convert hD using 1
    ring
  have hwprime : 0 < 2 * Ψ x * deriv Ψ x + 2 * A x * deriv A x := by
    rw [hvzero]
    simpa only [mul_zero, zero_add] using
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (hApos x)) (hAprime x)
  obtain ⟨b, hxb, hwinc⟩ := right_increase_of_hasDerivAt hwD hwprime
  have hddpos : ∀ y ∈ Ioo x b, 0 < deriv (deriv Ψ) y := by
    intro y hy
    have hwy : 0 < w y := hwzero.trans_lt (hwinc y hy)
    rw [hode y]
    exact mul_pos (mul_pos (sq_pos_of_pos hκ) (hΨpos y)) hwy
  have hvmono : StrictMonoOn (deriv Ψ) (Icc x b) :=
    strictMonoOn_of_deriv_pos (convex_Icc x b)
      hΨ.differentiable_deriv_two.continuous.continuousOn
      (fun y hy => hddpos y (by simpa only [interior_Icc] using hy))
  have hvpos : ∀ y ∈ Ioo x b, 0 < deriv Ψ y := by
    intro y hy
    have h := hvmono ⟨le_rfl, hxb.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
    simpa only [hvzero] using h
  have hψmono : StrictMonoOn Ψ (Icc x b) :=
    strictMonoOn_of_deriv_pos (convex_Icc x b) hΨ.continuous.continuousOn
      (fun y hy => hvpos y (by simpa only [interior_Icc] using hy))
  obtain ⟨z, hxz, hzb⟩ := exists_between hxb
  have hΨgrow : Ψ x < Ψ z := hψmono ⟨le_rfl, hxb.le⟩ ⟨hxz.le, hzb.le⟩ hxz
  obtain ⟨B, hBval, hzB⟩ :=
    ((hright.eventually (eventually_lt_nhds (hΨpos x))).and (eventually_gt_atTop z)).exists
  have hzI : z ∈ Icc x B := ⟨hxz.le, hzB.le⟩
  obtain ⟨c, hcI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hzI⟩ hΨ.continuous.continuousOn
  have hΨzc : Ψ z ≤ Ψ c := hmax hzI
  have hxc : x < c := by
    by_contra hn
    have heq : c = x := le_antisymm (le_of_not_gt hn) hcI.1
    rw [heq] at hΨzc
    exact hΨgrow.not_ge hΨzc
  have hcB : c < B := by
    by_contra hn
    have heq : c = B := le_antisymm hcI.2 (le_of_not_gt hn)
    rw [heq] at hΨzc
    linarith only [hΨzc, hBval, hΨgrow]
  have hΨxc : Ψ x < Ψ c := hΨgrow.trans_le hΨzc
  have hAxc : A x < A c := strictMono_of_deriv_pos hAprime hxc
  have hΨsq : Ψ x ^ 2 < Ψ c ^ 2 := by
    have hmul := mul_pos (sub_pos.mpr hΨxc) (add_pos (hΨpos c) (hΨpos x))
    nlinarith only [hmul]
  have hAsq : A x ^ 2 < A c ^ 2 := by
    have hmul := mul_pos (sub_pos.mpr hAxc) (add_pos (hApos c) (hApos x))
    nlinarith only [hmul]
  have hwc : 0 < Ψ c ^ 2 - 1 + A c ^ 2 := by
    linarith only [hwzero, hΨsq, hAsq]
  have hddc : 0 < deriv (deriv Ψ) c := by
    rw [hode c]
    exact mul_pos (mul_pos (sq_pos_of_pos hκ) (hΨpos c)) hwc
  have hddnonpos := CHMOGauge.second_deriv_nonpos_of_localMax
    (hmax.isLocalMax (Icc_mem_nhds hxc hcB)) hΨ.continuous.continuousAt
  exact hddc.not_ge hddnonpos

private theorem scalar_deriv_nonpos
    (κ : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hΨpos : ∀ x : ℝ, 0 < Ψ x) (hΨlt : ∀ x : ℝ, Ψ x < 1)
    (hApos : ∀ x : ℝ, 0 < A x) (hAprime : ∀ x : ℝ, 0 < deriv A x)
    (hode : ∀ x : ℝ, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hleft : Tendsto Ψ atBot (𝓝 1)) (hright : Tendsto Ψ atTop (𝓝 0)) :
    ∀ x : ℝ, deriv Ψ x ≤ 0 := by
  intro x
  by_contra hn
  have hvpos : 0 < deriv Ψ x := lt_of_not_ge hn
  obtain ⟨b, hxb, hinc⟩ := right_increase_of_hasDerivAt
    (hΨ.differentiable (by norm_num) x).hasDerivAt hvpos
  obtain ⟨y, hxy, hyb⟩ := exists_between hxb
  have hΨxy : Ψ x < Ψ y := hinc y ⟨hxy, hyb⟩
  obtain ⟨a, haΨ, hax⟩ :=
    ((hleft.eventually (eventually_gt_nhds (hΨlt x))).and (eventually_lt_atBot x)).exists
  have hxI : x ∈ Icc a y := ⟨hax.le, hxy.le⟩
  obtain ⟨c, hcI, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hxI⟩ hΨ.continuous.continuousOn
  have hΨcx : Ψ c ≤ Ψ x := hmin hxI
  have hac : a < c := by
    by_contra hn
    have heq : c = a := le_antisymm (le_of_not_gt hn) hcI.1
    rw [heq] at hΨcx
    exact haΨ.not_ge hΨcx
  have hcy : c < y := by
    by_contra hn
    have heq : c = y := le_antisymm hcI.2 (le_of_not_gt hn)
    rw [heq] at hΨcx
    exact hΨxy.not_ge hΨcx
  have hm : IsLocalMin Ψ c := hmin.isLocalMin (Icc_mem_nhds hac hcy)
  have hddnonneg := CHMOGauge.second_deriv_nonneg_of_localMin hm hΨ.continuous.continuousAt
  rw [hode c] at hddnonneg
  have hwc : 0 ≤ Ψ c ^ 2 - 1 + A c ^ 2 :=
    nonneg_of_mul_nonneg_right hddnonneg (mul_pos (sq_pos_of_pos hκ) (hΨpos c))
  exact no_stationary_nonneg_acceleration κ Ψ A hκ hΨ hA hΨpos hApos hAprime
    hode hright c hm.deriv_eq_zero hwc

/-- A supplied positive CHMO scalar profile with the source endpoints and
strict gauge signs is strictly decreasing. Positivity of the scalar and gauge
profiles remains a separately proved source component. -/
theorem scalar_deriv_neg
    (κ : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hΨpos : ∀ x : ℝ, 0 < Ψ x) (hΨlt : ∀ x : ℝ, Ψ x < 1)
    (hApos : ∀ x : ℝ, 0 < A x) (hAprime : ∀ x : ℝ, 0 < deriv A x)
    (hode : ∀ x : ℝ, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hleft : Tendsto Ψ atBot (𝓝 1)) (hright : Tendsto Ψ atTop (𝓝 0)) :
    ∀ x : ℝ, deriv Ψ x < 0 := by
  have hnonpos := scalar_deriv_nonpos κ Ψ A hκ hΨ hA hΨpos hΨlt hApos hAprime hode hleft hright
  intro x
  by_contra hn
  have hvzero : deriv Ψ x = 0 := le_antisymm (hnonpos x) (le_of_not_gt hn)
  have hm : IsLocalMax (deriv Ψ) x := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hvzero]
    exact hnonpos y
  have hddzero : deriv (deriv Ψ) x = 0 := hm.deriv_eq_zero
  have hproduct : κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) = 0 := (hode x).symm.trans hddzero
  have hwzero : Ψ x ^ 2 - 1 + A x ^ 2 = 0 :=
    (mul_eq_zero.mp hproduct).resolve_left (mul_pos (sq_pos_of_pos hκ) (hΨpos x)).ne'
  exact no_stationary_nonneg_acceleration κ Ψ A hκ hΨ hA hΨpos hApos hAprime hode hright
    x hvzero hwzero.ge

/-- Joint qualitative conclusion of CHMO Lemma 2.2 for the same supplied
classical boundary-value pair. Every range and sign estimate is produced by
proved components, not assumed as an outer premise. This does not assert
existence of such a pair. -/
theorem qualitative_properties_of_chmo
    (κ h : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ) (hh : 0 < h)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0))
    (hAright : Tendsto (deriv A) atTop (𝓝 h)) :
    ∀ x : ℝ, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧
      0 < A x ∧ 0 < deriv A x ∧ 0 < deriv (deriv A) x := by
  have hgauge := CHMOGauge.gauge_positive κ h Ψ A hh hΨ hA hode hAleft hAright
  have hrange := CHMOScalarRange.scalar_range κ Ψ A hκ hΨ (fun x => (hode x).1)
    hΨleft hΨright (fun x => (hgauge x).1)
  have hpositive := CHMOScalarPositivity.scalar_positive_of_chmo κ h Ψ A hκ hh
    hΨ hA hode hΨleft hΨright hAleft hAright
  have hnegative := scalar_deriv_neg κ Ψ A hκ hΨ hA hpositive
    (fun x => (hrange x).2) (fun x => (hgauge x).1) (fun x => (hgauge x).2.1)
    (fun x => (hode x).1) hΨleft hΨright
  intro x
  have hstrictcurv : 0 < deriv (deriv A) x := by
    rw [(hode x).2]
    exact mul_pos (sq_pos_of_pos (hpositive x)) (hgauge x).1
  exact ⟨hpositive x, (hrange x).2, hnegative x, (hgauge x).1,
    (hgauge x).2.1, hstrictcurv⟩

end GiantVortex.CHMOScalarMonotonicity

end
