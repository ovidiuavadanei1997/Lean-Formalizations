module

public import GiantVortex.WeightedExponentialTail
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Vanishing of the terminal scalar flux and integration of its equation. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialStatic

-- A positive limiting flux would force a fixed increase on every [u,2u].
private theorem flux_limit_zero {φ : ℝ → ℝ} {L : ℝ}
    (hd : DifferentiableOn ℝ φ (Ioi 0)) (hm : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ deriv φ r)
    (ht : Tendsto φ atTop (𝓝 1)) (h : Tendsto (fun u => u * deriv φ u) atTop (𝓝 L)) :
    L = 0 := by
  have hn : 0 ≤ L := ge_of_tendsto h (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using mul_nonneg hx.le (hm x hx))
  apply le_antisymm _ hn
  apply le_of_not_gt
  intro hL
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.eventually_const_lt (half_lt_self hL))
  have hs : Tendsto (fun u : ℝ => φ (2*u) - φ u) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, sub_self] using
      (ht.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))).sub ht
  obtain ⟨u, ⟨hu, hua⟩, hsmall⟩ := (((eventually_gt_atTop (0 : ℝ)).and
    (eventually_ge_atTop a)).and (hs.eventually_lt_const
      (show 0 < L / 4 by positivity))).exists
  have hd' := hd.mono (show Icc u (2 * u) ⊆ Ioi (0 : ℝ) from fun _ hx => hu.trans_le hx.1)
  obtain ⟨t, ht', he⟩ := exists_deriv_eq_slope φ (lt_two_mul_self hu)
    hd'.continuousOn (hd'.mono Ioo_subset_Icc_self)
  rw [show 2*u-u=u by ring] at he
  have hdv := (eq_div_iff hu.ne').mp he
  have hi := mul_le_mul_of_nonneg_right ht'.2.le (hm t (hu.trans ht'.1))
  have hbig := ha t (hua.trans ht'.1.le)
  linarith only [hi, hdv, hbig, hsmall]

private theorem weighted_majorant {q u D : ℝ} {G : ℝ → ℝ}
    (hq : 0 < q) (hu : 1 ≤ u) (hc : ContinuousOn G (Ioi u))
    (hb : ∀ s ∈ Ioi u, |G s| ≤ D * Real.exp (-q * s)) :
    IntegrableOn (fun s => s * G s) (Ioi u) ∧
      |∫ s in Ioi u, s * G s| ≤
        D * Real.exp (-q * u) * (u / q + 1 / q^2) := by
  let L := D * Real.exp (-q * u)
  have hu0 := zero_le_one.trans hu
  have hi := (weighted_exponential_tail_integrable hq hu0).const_mul L
  have hle : ∀ᵐ s ∂volume.restrict (Ioi u),
      ‖s * G s‖ ≤ L * (s * Real.exp (-q * (s - u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 := hu0.trans (show u < s from hs).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
    refine (mul_le_mul_of_nonneg_left (hb s hs) hs0).trans_eq ?_
    dsimp only [L]
    rw [mul_left_comm (D * _), mul_assoc D, ← Real.exp_add,
      show -q * u + -q * (s - u) = -q * s by ring]
  refine ⟨hi.mono' ((continuousOn_id.mul hc).aestronglyMeasurable measurableSet_Ioi) hle, ?_⟩
  have h := norm_integral_le_of_norm_le hi hle
  rw [Real.norm_eq_abs, integral_const_mul, weighted_exponential_tail_integral hq hu0] at h
  exact h

/-- Integrate the exact flux back from infinity. The first weighted
exponential moment preserves the same decay rate after division by u. -/
theorem scalar_flux_bound {q R D : ℝ} {φ G : ℝ → ℝ}
    (hq : 0 < q) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hd : DifferentiableOn ℝ φ (Ioi 0)) (hm : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ deriv φ r)
    (ht : Tendsto φ atTop (𝓝 1)) (hc : ContinuousOn G (Ici R))
    (hflux : ∀ u ∈ Ici R, HasDerivAt (fun s => s * deriv φ s) (u * G u) u)
    (hb : ∀ u ∈ Ici R, |G u| ≤ D * Real.exp (-q * u)) :
    ∀ u ∈ Ici R, u * deriv φ u = -(∫ s in Ioi u, s * G s) ∧
      |deriv φ u| ≤ D * (1 / q + 1 / q^2) * Real.exp (-q * u) := by
  intro u hu
  have hu1 := hR.trans hu
  have hu0 := zero_lt_one.trans_le hu1
  have hs : Ioi u ⊆ Ici R := fun _ hx => hu.trans (le_of_lt hx)
  obtain ⟨hi, hbound⟩ := weighted_majorant hq hu1 (hc.mono hs) (fun s hx => hb s (hs hx))
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun s hx => hflux s (hs hx)) hi
  rw [flux_limit_zero hd hm ht hl] at hl
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s hx => hflux s (hu.trans hx)) hi hl
  rw [zero_sub] at he
  refine ⟨by rw [he, neg_neg], ?_⟩
  rw [he, abs_neg, abs_mul, abs_of_pos hu0] at hbound
  apply le_of_mul_le_mul_left _ hu0
  refine hbound.trans ?_
  have hdiv := div_le_div_of_nonneg_right hu1 (sq_nonneg q)
  calc
    _ ≤ D * Real.exp (-q * u) * (u / q + u / q^2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) (by positivity)
    _ = _ := by ring

end GiantVortex.RadialStatic
end
