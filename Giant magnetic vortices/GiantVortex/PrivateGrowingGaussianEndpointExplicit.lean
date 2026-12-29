module

public import GiantVortex.PrivateGrowingGaussianEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit coefficients for the growing Gaussian endpoint estimate. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateGrowingGaussianEndpoint

/-- The coefficient depends only on p and E; the onset, integrand, basepoint, and
finite starting contribution affect only the eventual threshold. -/
theorem perturbed_endpoint_difference_bound_explicit (p E : ℝ) (hE : 0 ≤ E) :
    ∀ (g : ℝ → ℝ),
      LocallyIntegrableOn g (Ioi 0) →
      (∀ᶠ r : ℝ in atTop, |g r / growth p r - 1| ≤ E / r ^ 2) →
      ∀ r0 : ℝ, 0 < r0 →
      ∀ᶠ r : ℝ in atTop,
        |(∫ s in r0..r, g s) - growth (p - 1) r| ≤ (1 + 2 * (E + |p - 1|)) * growth (p - 3) r := by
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

theorem perturbed_endpoint_relative_bound_explicit (p E : ℝ) (hE : 0 ≤ E)
    (g : ℝ → ℝ) (hg : LocallyIntegrableOn g (Ioi 0))
    (herr : ∀ᶠ r : ℝ in atTop, |g r / growth p r - 1| ≤ E / r ^ 2)
    (r0 : ℝ) (hr0 : 0 < r0) :
    ∀ᶠ r : ℝ in atTop,
      |(∫ s in r0..r, g s) / growth (p - 1) r - 1| ≤
        (1 + 2 * (E + |p - 1|)) / r ^ 2 := by
  filter_upwards [perturbed_endpoint_difference_bound_explicit p E hE g hg herr r0 hr0,
    eventually_gt_atTop (0 : ℝ)] with r hr hrpos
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

theorem reflected_endpoint_relative_bound_explicit (p E : ℝ) (hE : 0 ≤ E)
    (f : ℝ → ℝ) (hf : LocallyIntegrableOn (fun r => f (-r)) (Ioi 0))
    (herr : ∀ᶠ r : ℝ in atTop, |f (-r) / growth p r - 1| ≤ E / r ^ 2)
    (r0 : ℝ) (hr0 : 0 < r0) :
    ∀ᶠ r : ℝ in atTop,
      |(∫ s in -r0..-r, f s) / (-growth (p - 1) r) - 1| ≤
        (1 + 2 * (E + |p - 1|)) / r ^ 2 := by
  filter_upwards [perturbed_endpoint_relative_bound_explicit p E hE
    (fun r => f (-r)) hf herr r0 hr0] with r hr
  rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_symm] at hr
  simpa only [neg_div, div_neg, neg_neg] using hr

end GiantVortex.PrivateGrowingGaussianEndpoint

end
