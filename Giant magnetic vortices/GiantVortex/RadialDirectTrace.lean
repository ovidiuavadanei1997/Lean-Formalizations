module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Endpoint limits from finite radial energy and monotonicity of the magnetic profile. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.RadialDirect

private theorem weighted_product_bound {r : ℝ} (hr : 0 < r) (d f : ℝ) :
    ‖d * f + f * d‖ ≤ r * d ^ 2 + f ^ 2 / r := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hr
    rw [neg_mul, add_mul, div_mul_cancel₀ _ hr.ne']
    linarith only [sq_nonneg (r * d + f)]
  · apply le_of_mul_le_mul_right _ hr
    rw [add_mul (r * d ^ 2), div_mul_cancel₀ _ hr.ne']
    linarith only [sq_nonneg (r * d - f)]

private theorem exists_small_of_inv {s : Set ℝ} {f g : ℝ → ℝ} {δ : ℝ}
    (hs : MeasurableSet s) (hpos : s ⊆ Ioi 0)
    (hinv : ¬ IntegrableOn (fun x => x⁻¹) s) (hg : IntegrableOn g s)
    (hb : ∀ r ∈ s, f r ^ 2 / r ≤ g r) (hδ : 0 < δ) :
    ∃ r ∈ s, f r ^ 2 < δ := by
  by_contra h
  apply hinv
  refine Integrable.mono' (hg.div_const δ) measurable_id.inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with r hr
  have hp : 0 < r := hpos hr
  have hl : δ ≤ f r ^ 2 := le_of_not_gt (fun ht => h ⟨r, hr, ht⟩)
  change ‖r⁻¹‖ ≤ g r / δ
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), le_div_iff₀ hδ, mul_comm, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hl hp.le).trans (hb r hr)

-- Integrate the derivative of (φ − c)² on the interval joining y to x.
private theorem sq_sub_le_integral {s : Set ℝ} {φ g : ℝ → ℝ} {c x y : ℝ}
    (hac : ∀ A B : ℝ, 0 < A → A ≤ B → AbsolutelyContinuousOnInterval φ A B)
    (hs : MeasurableSet s) (hc : OrdConnected s) (hpos : s ⊆ Ioi 0)
    (hg : IntegrableOn g s)
    (hb : ∀ r ∈ s, r * (deriv φ r) ^ 2 + (φ r - c) ^ 2 / r ≤ g r)
    (hx : x ∈ s) (hy : y ∈ s) :
    (φ x - c) ^ 2 - (φ y - c) ^ 2 ≤ ∫ r in s, g r := by
  have hφ : AbsolutelyContinuousOnInterval φ y x := by
    rcases le_total y x with h | h
    · exact hac y x (hpos hy) h
    · exact (hac x y (hpos hx) h).symm
  have hf : AbsolutelyContinuousOnInterval (fun r => φ r - c) y x :=
    hφ.sub (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hu : uIoc y x ⊆ s := uIoc_subset_uIcc.trans (hc.uIcc_subset hy hx)
  have hg0 : 0 ≤ᵐ[volume.restrict s] g := by
    filter_upwards [ae_restrict_mem hs] with r hr
    exact (norm_nonneg _).trans ((weighted_product_bound (hpos hr) _ _).trans (hb r hr))
  rw [sq, sq, ← hf.integral_deriv_mul_eq_sub hf]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  refine le_trans ?_ (setIntegral_mono_set hg hg0 hu.eventuallySubset)
  refine norm_integral_le_of_norm_le (hg.mono_set hu) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [deriv_sub_const]
  exact (weighted_product_bound (hpos (hu hr)) _ _).trans (hb r (hu hr))

-- Divergence of the reciprocal weight supplies a point y with small error.
-- The oscillation bound then controls every other point of the same interval.
private theorem dist_lt_of_integral_lt {s : Set ℝ} {φ g : ℝ → ℝ} {c ε : ℝ}
    (hac : ∀ A B : ℝ, 0 < A → A ≤ B → AbsolutelyContinuousOnInterval φ A B)
    (hs : MeasurableSet s) (hc : OrdConnected s) (hpos : s ⊆ Ioi 0)
    (hinv : ¬ IntegrableOn (fun x => x⁻¹) s) (hg : IntegrableOn g s)
    (hb : ∀ r ∈ s, r * (deriv φ r) ^ 2 + (φ r - c) ^ 2 / r ≤ g r)
    (hε : 0 < ε) (hi : (∫ r in s, g r) < ε ^ 2 / 2) :
    ∀ x ∈ s, dist (φ x) c < ε := by
  have hb' : ∀ r ∈ s, (φ r - c) ^ 2 / r ≤ g r := by
    intro r hr
    exact (le_add_of_nonneg_left (mul_nonneg (hpos hr).le (sq_nonneg _))).trans (hb r hr)
  obtain ⟨y, hy, hsmall⟩ := exists_small_of_inv (f := fun r => φ r - c)
    hs hpos hinv hg hb' (half_pos (sq_pos_of_pos hε))
  intro x hx
  rw [Real.dist_eq]
  have hdiff := sq_sub_le_integral hac hs hc hpos hg hb hx hy
  exact abs_lt_of_sq_lt_sq (by linarith only [hdiff, hsmall, hi]) hε.le

private theorem tendsto_origin_of_energy {φ g : ℝ → ℝ}
    (hac : ∀ A B : ℝ, 0 < A → A ≤ B → AbsolutelyContinuousOnInterval φ A B)
    (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ᶠ r in 𝓝[>] 0, r * (deriv φ r) ^ 2 + φ r ^ 2 / r ≤ g r) :
    Tendsto φ (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun b => ∫ r in Ioc 0 b, g r) (𝓝[>] 0) (𝓝 0) := by
    have h := (hg.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
    have h' := h.const_sub (∫ r in Ioi 0, g r)
    rw [sub_self] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b (hpos : 0 < b)
    rw [intervalIntegral.integral_Ioi_sub_Ioi hg hpos.le, intervalIntegral.integral_of_le hpos.le]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hi := ht.eventually (gt_mem_nhds (half_pos (sq_pos_of_pos hε)))
  obtain ⟨b, hpos, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hb.and hi)
  have hinv : ¬ IntegrableOn (fun x => x⁻¹) (Ioc 0 b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le, intervalIntegrable_inv_iff]
    exact fun h => h.elim hpos.ne (fun h0 => h0 left_mem_uIcc)
  have hsmall : (∫ r in Ioc 0 b, g r) < ε ^ 2 / 2 := (hsub ⟨hpos, le_rfl⟩).2
  filter_upwards [Ioc_mem_nhdsGT hpos] with x hx
  refine dist_lt_of_integral_lt hac measurableSet_Ioc inferInstance Ioc_subset_Ioi_self
    hinv (hg.mono_set Ioc_subset_Ioi_self) ?_ hε hsmall x hx
  intro r hr
  rw [sub_zero]
  exact (hsub hr).1

private theorem tendsto_one_of_energy {φ g : ℝ → ℝ}
    (hac : ∀ A B : ℝ, 0 < A → A ≤ B → AbsolutelyContinuousOnInterval φ A B)
    (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ᶠ r in atTop, r * (deriv φ r) ^ 2 + (φ r - 1) ^ 2 / r ≤ g r) :
    Tendsto φ atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun b => ∫ r in Ioi b, g r) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hi := ht.eventually (gt_mem_nhds (half_pos (sq_pos_of_pos hε)))
  obtain ⟨b, hsub⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (hb.and hi))
  have hpos : Ioi b ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (hsub b le_rfl).1.le
  filter_upwards [Ioi_mem_atTop b] with x hx
  exact dist_lt_of_integral_lt hac measurableSet_Ioi inferInstance hpos not_integrableOn_Ioi_inv
    (hg.mono_set hpos) (fun r hr => (hsub r hr.le).2.1) hε (hsub b le_rfl).2.2 x hx

private theorem sq_div_le_coupling {r y : ℝ} (hr : 0 < r) (hy : 1 / 2 ≤ y) (x : ℝ) :
    x ^ 2 / r ≤ (2 * y * x) ^ 2 / r := by
  apply div_le_div_of_nonneg_right _ hr.le
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith only [hy]))

private theorem sq_div_le_potential {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    (x - 1) ^ 2 / r ≤ r * (1 - x ^ 2) ^ 2 := by
  calc
    (x - 1) ^ 2 / r ≤ (x - 1) ^ 2 := div_le_self (sq_nonneg _) hr
    _ ≤ (1 + x) ^ 2 * (x - 1) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right hx))
    _ = (1 - x ^ 2) ^ 2 := by ring
    _ ≤ r * (1 - x ^ 2) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hr

private theorem magnetic_tendsto_zero {φ a : ℝ → ℝ}
    (ht : Tendsto φ atTop (𝓝 1)) (ha : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ a r)
    (ham : AntitoneOn a (Ioi 0))
    (hc : IntegrableOn (fun r => (2 * a r * φ r) ^ 2 / r) (Ioi 0)) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (ht.eventually (lt_mem_nhds (half_lt_self zero_lt_one))))
  have hpos : Ioi b ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (hb b le_rfl).1.le
  have hb' : ∀ r ∈ Ioi b, a r ^ 2 / r ≤ (2 * a r * φ r) ^ 2 / r := by
    intro r hr
    rw [mul_right_comm 2]
    exact sq_div_le_coupling (hpos hr) (hb r hr.le).2.le _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hsmall⟩ := exists_small_of_inv measurableSet_Ioi hpos not_integrableOn_Ioi_inv
    (hc.mono_set hpos) hb' (sq_pos_of_pos hε)
  filter_upwards [eventually_ge_atTop y] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (hpos hy) hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha x hx0)]
  exact (ham (hpos hy) hx0 hx).trans_lt
    ((le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq hsmall hε.le))

/-- Finite energy and the magnetic value at zero force both scalar limits.
Monotonicity then ensures that the magnetic profile vanishes at infinity. -/
theorem energy_traces {n : ℕ} {β : ℝ} {φ a : ℝ → ℝ}
    (hn : 1 ≤ n) (hβ : 0 < β)
    (hac : ∀ A B : ℝ, 0 < A → A ≤ B → AbsolutelyContinuousOnInterval φ A B)
    (hφ : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ r) (ha : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ a r)
    (ha0 : Tendsto a (𝓝[>] 0) (𝓝 1)) (ham : AntitoneOn a (Ioi 0))
    (hG : IntegrableOn (fun r => r * (deriv φ r) ^ 2) (Ioi 0))
    (hC : IntegrableOn (fun r => (n : ℝ) ^ 2 / r * a r ^ 2 * φ r ^ 2) (Ioi 0))
    (hP : IntegrableOn (fun r => β / 2 * r * (1 - φ r ^ 2) ^ 2) (Ioi 0)) :
    Tendsto φ (𝓝[>] 0) (𝓝 0) ∧ Tendsto φ atTop (𝓝 1) ∧ Tendsto a atTop (𝓝 0) := by
  have hc : IntegrableOn (fun r => (2 * a r * φ r) ^ 2 / r) (Ioi 0) := by
    refine (hC.const_mul (4 / (n : ℝ) ^ 2)).congr ?_
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    field_simp
    ring
  have hp : IntegrableOn (fun r => r * (1 - φ r ^ 2) ^ 2) (Ioi 0) := by
    refine (hP.const_mul (2 / β)).congr ?_
    filter_upwards with r
    field_simp
  have ht : Tendsto φ atTop (𝓝 1) := by
    refine tendsto_one_of_energy hac (hG.add hp) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact add_le_add le_rfl (sq_div_le_potential hr (hφ r (zero_lt_one.trans_le hr)))
  refine ⟨tendsto_origin_of_energy hac (hG.add hc) ?_, ht, magnetic_tendsto_zero ht ha ham hc⟩
  filter_upwards [self_mem_nhdsWithin, ha0.eventually (lt_mem_nhds (half_lt_self zero_lt_one))]
    with r (hr : 0 < r) hr'
  exact add_le_add le_rfl (sq_div_le_coupling hr hr'.le _)

end GiantVortex.RadialDirect

end
