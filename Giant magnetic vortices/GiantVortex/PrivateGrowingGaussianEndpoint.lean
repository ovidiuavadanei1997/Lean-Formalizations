module

public import GiantVortex.PrivateGaussianMomentsBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Growing real-power Gaussian endpoint estimates, with constants before basepoints. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateGrowingGaussianEndpoint

@[expose] noncomputable def growth (p r : ℝ) : ℝ := r ^ p * exp (r ^ 2 / 2)

theorem growth_pos (p : ℝ) {r : ℝ} (hr : 0 < r) : 0 < growth p r :=
  mul_pos (rpow_pos_of_pos hr p) (exp_pos _)

theorem growth_continuousAt (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (growth p) r :=
  (continuousAt_id.rpow_const (Or.inl hr.ne')).mul (by fun_prop)

theorem growth_continuousOn (p : ℝ) : ContinuousOn (growth p) (Ioi 0) :=
  fun _ hr => (growth_continuousAt p hr).continuousWithinAt

theorem growth_intervalIntegrable (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (growth p) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact (growth_continuousOn p).mono (fun _ hr => (lt_min ha hb).trans_le hr.1)

theorem growth_sub_two (p : ℝ) {r : ℝ} (hr : 0 < r) :
    growth (p - 2) r = growth p r / r ^ 2 := by
  dsimp only [growth]
  rw [rpow_sub hr, rpow_two]
  ring

theorem growth_hasDerivAt (p : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (growth (p - 1))
      (growth p r + (p - 1) * growth (p - 2) r) r := by
  have h := PrivateGaussianMoments.density_hasDerivAt (p - 1) (-(1 / 2)) hr
  simp only [show p - 1 - 1 = p - 2 by ring,
    show p - 1 + 1 = p by ring] at h
  dsimp only [PrivateGaussianMoments.density] at h
  simp_rw [show ∀ s : ℝ, - -(1 / 2 : ℝ) * s ^ 2 = s ^ 2 / 2 by intro s; ring] at h
  convert h using 1
  · funext s
    dsimp only [growth, PrivateGaussianMoments.density]
    rw [show - -(1 / 2 : ℝ) * s ^ 2 = s ^ 2 / 2 by ring]
  · dsimp only [growth]
    ring

theorem growth_tendsto_atTop (p : ℝ) : Tendsto (growth p) atTop atTop := by
  have hzero := PrivateGaussianMoments.density_tendsto_zero (-p)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hpos : ∀ᶠ r : ℝ in atTop,
      PrivateGaussianMoments.density (-p) (1 / 2) r ∈ Ioi (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact PrivateGaussianMoments.density_pos _ _ hr
  have hinv := (tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩).inv_tendsto_nhdsGT_zero
  apply hinv.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp only [growth, PrivateGaussianMoments.density, Pi.inv_apply]
  rw [mul_inv, ← exp_neg, rpow_neg hr.le, inv_inv]
  rw [show -(-(1 / 2 : ℝ) * r ^ 2) = r ^ 2 / 2 by ring]

theorem flux_integral (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ r in a..b, growth p r + (p - 1) * growth (p - 2) r) =
      growth (p - 1) b - growth (p - 1) a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr
    exact growth_hasDerivAt p (lt_of_lt_of_le (lt_min ha hb) hr.1)
  · exact (growth_intervalIntegrable p ha hb).add
      ((growth_intervalIntegrable (p - 2) ha hb).const_mul (p - 1))

theorem primitive_upper_bound (p : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hcut : 2 * |p - 1| ≤ a ^ 2) :
    (∫ r in a..b, growth p r) ≤ 2 * growth (p - 1) b := by
  have hb : 0 < b := ha.trans_le hab
  have hi := growth_intervalIntegrable p ha hb
  have hj := (growth_intervalIntegrable (p - 2) ha hb).const_mul (p - 1)
  have hcompare := intervalIntegral.integral_mono_on hab hi
    ((hi.add hj).const_mul 2) (fun r hr => ?_)
  · rw [intervalIntegral.integral_const_mul, flux_integral p ha hb] at hcompare
    have hapos := growth_pos (p - 1) ha
    linarith only [hcompare, hapos]
  · have hrpos : 0 < r := ha.trans_le hr.1
    have hsq : 0 < r ^ 2 := sq_pos_of_pos hrpos
    have hcutr : 2 * |p - 1| ≤ r ^ 2 :=
      hcut.trans ((sq_le_sq₀ ha.le hrpos.le).2 hr.1)
    rw [growth_sub_two p hrpos]
    have hcoeff : -(1 / 2 : ℝ) ≤ (p - 1) / r ^ 2 := by
      apply (le_div_iff₀ hsq).2
      nlinarith only [hcutr, neg_abs_le (p - 1)]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (growth_pos p hrpos).le
    rw [show (p - 1) * (growth p r / r ^ 2) =
      (p - 1) / r ^ 2 * growth p r by ring]
    linarith only [hmul]

theorem locallyIntegrable_intervalIntegrable {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff']
  exact hg.integrableOn_compact_subset
    (fun _ hr => (lt_min ha hb).trans_le hr.1) isCompact_uIcc

theorem relative_error_to_difference (p E : ℝ) {g : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (herror : |g r / growth p r - 1| ≤ E / r ^ 2) :
    |g r - growth p r| ≤ E * growth (p - 2) r := by
  have hp := growth_pos p hr
  have h := mul_le_mul_of_nonneg_right herror hp.le
  have hid : (g r / growth p r - 1) * growth p r = g r - growth p r := by
    field_simp
  have habs : |(g r / growth p r - 1) * growth p r| =
      |g r / growth p r - 1| * growth p r := by
    rw [abs_mul, abs_of_pos hp]
  rw [← habs, hid] at h
  rw [growth_sub_two p hr]
  convert h using 1
  ring

/-- The coefficient depends only on p and E; the onset, integrand, basepoint, and
finite starting contribution affect only the eventual threshold. -/
theorem perturbed_endpoint_difference_bound (p E : ℝ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℝ),
      LocallyIntegrableOn g (Ioi 0) →
      (∀ᶠ r : ℝ in atTop, |g r / growth p r - 1| ≤ E / r ^ 2) →
      ∀ r0 : ℝ, 0 < r0 →
      ∀ᶠ r : ℝ in atTop,
        |(∫ s in r0..r, g s) - growth (p - 1) r| ≤ C * growth (p - 3) r := by
  refine ⟨1 + 2 * (E + |p - 1|), by positivity, ?_⟩
  intro g hg herror r0 hr0
  obtain ⟨a0, ha0⟩ := eventually_atTop.1 herror
  let a : ℝ := max r0 (max 1 (max a0 (2 * |p - 3|)))
  have har0 : r0 ≤ a := le_max_left _ _
  have haone : 1 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have haa0 : a0 ≤ a := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hacut : 2 * |p - 3| ≤ a := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have ha : 0 < a := hr0.trans_le har0
  have hacut' : 2 * |(p - 2) - 1| ≤ a ^ 2 := by
    rw [show p - 2 - 1 = p - 3 by ring]
    nlinarith only [haone, hacut]
  have hga := locallyIntegrable_intervalIntegrable hg hr0 ha
  let K : ℝ := |(∫ s in r0..a, g s) - growth (p - 1) a|
  have habsorb : ∀ᶠ r : ℝ in atTop, K ≤ growth (p - 3) r :=
    (growth_tendsto_atTop (p - 3)).eventually (eventually_ge_atTop K)
  filter_upwards [eventually_ge_atTop a, habsorb] with r har hK
  have hr : 0 < r := ha.trans_le har
  have hgr := locallyIntegrable_intervalIntegrable hg ha hr
  have hfp := growth_intervalIntegrable p ha hr
  have hfm := growth_intervalIntegrable (p - 2) ha hr
  have hfd := hgr.sub hfp
  have hdiff : |∫ s in a..r, g s - growth p s| ≤
      E * ∫ s in a..r, growth (p - 2) s := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le har (by
      apply Filter.Eventually.of_forall
      intro s hs
      rw [Real.norm_eq_abs]
      exact relative_error_to_difference p E (ha.trans_le hs.1.le)
        (ha0 s (haa0.trans hs.1.le))) (hfm.const_mul E)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm
    exact hnorm
  have hnonneg : 0 ≤ ∫ s in a..r, growth (p - 2) s :=
    intervalIntegral.integral_nonneg har
      (fun s hs => (growth_pos (p - 2) (ha.trans_le hs.1)).le)
  have hflux := flux_integral p ha hr
  rw [intervalIntegral.integral_add hfp (hfm.const_mul (p - 1)),
    intervalIntegral.integral_const_mul] at hflux
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hga hgr
  have herrorIdentity : (∫ s in r0..r, g s) - growth (p - 1) r =
      ((∫ s in r0..a, g s) - growth (p - 1) a) +
      ((∫ s in a..r, g s - growth p s) -
        (p - 1) * ∫ s in a..r, growth (p - 2) s) := by
    rw [intervalIntegral.integral_sub hgr hfp]
    linarith only [hsplit, hflux]
  rw [herrorIdentity]
  have hmoment := primitive_upper_bound (p - 2) ha har hacut'
  rw [show p - 2 - 1 = p - 3 by ring] at hmoment
  calc
    _ ≤ K + (|∫ s in a..r, g s - growth p s| +
        |(p - 1) * ∫ s in a..r, growth (p - 2) s|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ = K + (|∫ s in a..r, g s - growth p s| +
        |p - 1| * ∫ s in a..r, growth (p - 2) s) := by
      rw [abs_mul, abs_of_nonneg hnonneg]
    _ ≤ K + (E + |p - 1|) * ∫ s in a..r, growth (p - 2) s := by
      linarith only [hdiff]
    _ ≤ growth (p - 3) r + (E + |p - 1|) * (2 * growth (p - 3) r) :=
      add_le_add hK (mul_le_mul_of_nonneg_left hmoment (by positivity))
    _ = (1 + 2 * (E + |p - 1|)) * growth (p - 3) r := by ring

theorem perturbed_endpoint_relative_bound (p E : ℝ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℝ),
      LocallyIntegrableOn g (Ioi 0) →
      (∀ᶠ r : ℝ in atTop, |g r / growth p r - 1| ≤ E / r ^ 2) →
      ∀ r0 : ℝ, 0 < r0 →
      ∀ᶠ r : ℝ in atTop,
        |(∫ s in r0..r, g s) / growth (p - 1) r - 1| ≤ C / r ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := perturbed_endpoint_difference_bound p E hE
  refine ⟨C, hC, ?_⟩
  intro g hg herr r0 hr0
  filter_upwards [hbound g hg herr r0 hr0, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
  have hp := growth_pos (p - 1) hrpos
  have heq : (∫ s in r0..r, g s) / growth (p - 1) r - 1 =
      ((∫ s in r0..r, g s) - growth (p - 1) r) / growth (p - 1) r := by
    field_simp
  rw [heq, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  have hshift := growth_sub_two (p - 1) hrpos
  rw [show p - 1 - 2 = p - 3 by ring] at hshift
  rw [hshift] at hr
  convert hr using 1
  ring

/-- Literal primitive, with leading coefficient one and a p-only error bound. -/
theorem gaussian_growing_endpoint (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r0 : ℝ, 0 < r0 →
      ∀ᶠ r : ℝ in atTop,
        |(∫ s in r0..r, s ^ p * exp (s ^ 2 / 2)) /
          (r ^ (p - 1) * exp (r ^ 2 / 2)) - 1| ≤ C / r ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := perturbed_endpoint_relative_bound p 0 le_rfl
  refine ⟨C, hC, ?_⟩
  intro r0 hr0
  have he : ∀ᶠ r : ℝ in atTop, |growth p r / growth p r - 1| ≤ 0 / r ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [div_self (growth_pos p hr).ne', sub_self, abs_zero, zero_div]
  exact hbound (growth p)
    ((growth_continuousOn p).locallyIntegrableOn measurableSet_Ioi) he r0 hr0

/-- Literal perturbed integrand theorem, exposing the precise real-power scale. -/
theorem perturbed_gaussian_growing_endpoint (p E : ℝ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℝ),
      LocallyIntegrableOn g (Ioi 0) →
      (∀ᶠ r : ℝ in atTop,
        |g r / (r ^ p * exp (r ^ 2 / 2)) - 1| ≤ E / r ^ 2) →
      ∀ r0 : ℝ, 0 < r0 →
      ∀ᶠ r : ℝ in atTop,
        |(∫ s in r0..r, g s) / (r ^ (p - 1) * exp (r ^ 2 / 2)) - 1| ≤ C / r ^ 2 :=
  perturbed_endpoint_relative_bound p E hE

/-- Reflection preserves the literal integral and fixes its leading sign. -/
theorem reflected_perturbed_gaussian_growing_endpoint (p E : ℝ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ),
      LocallyIntegrableOn (fun r => f (-r)) (Ioi 0) →
      (∀ᶠ r : ℝ in atTop,
        |f (-r) / (r ^ p * exp (r ^ 2 / 2)) - 1| ≤ E / r ^ 2) →
      ∀ r0 : ℝ, 0 < r0 →
      ∀ᶠ r : ℝ in atTop,
        |(∫ s in -r0..-r, f s) / (-(r ^ (p - 1) * exp (r ^ 2 / 2))) - 1|
          ≤ C / r ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := perturbed_gaussian_growing_endpoint p E hE
  refine ⟨C, hC, ?_⟩
  intro f hf herr r0 hr0
  filter_upwards [hbound (fun r => f (-r)) hf herr r0 hr0] with r hr
  rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_symm] at hr
  simpa only [neg_div, div_neg, neg_neg] using hr

end GiantVortex.PrivateGrowingGaussianEndpoint

end
