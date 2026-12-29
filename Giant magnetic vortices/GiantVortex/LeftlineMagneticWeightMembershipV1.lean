module

public import GiantVortex.LeftlineGreenCompanionPrivateV1
public import GiantVortex.LeftlineMagneticGreen
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw magnetic Green weight positivity and actual domination estimates

All weights are literal actual integrals. Their positivity and jets, and the
forcing's actual zeroth/first moments, are proved before weighted quotients
are considered. The inverse-distance coupling comparison supplies both
position and velocity estimates without any prior weighted bound on a raw
magnetic solution. Local clamps are used only for canonical ray FTC input
and agree on every entire actual integration ray.
-/

public section

open Real Set Filter MeasureTheory

namespace GiantVortex.LeftlineMagneticWeightMembershipV1

open LeftlineMagneticGreenCompanion

/-- Strict positivity of BOTH actual Green weights follows from positivity
throughout the ray, positive measure, and actual moment integrability. -/
theorem green_weights_pos {b : ℝ} {h0 : ℝ → ℝ}
    (hpos : ∀ t ∈ Iic b, 0 < h0 t)
    (hh0 : IntegrableOn h0 (Iic b))
    (hth0 : IntegrableOn (fun t : ℝ => t * h0 t) (Iic b)) :
    ∀ y ∈ Iic b,
      0 < (∫ t : ℝ in Iic y, (y - t) * h0 t) ∧
      0 < (∫ t : ℝ in Iic y, h0 t) := by
  intro y hy
  have hm : 0 < volume (Iio y) := by
    rw [Real.volume_Iio]
    exact bot_lt_top
  constructor
  · have hn : ∀ᵐ t ∂volume.restrict (Iic y), 0 ≤ (y - t) * h0 t := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      exact mul_nonneg (sub_nonneg.mpr ht) (hpos t (ht.trans hy)).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn
      (green_kernel_integrableOn hh0 hth0 hy)).2
    apply hm.trans_le (measure_mono ?_)
    intro t ht
    exact ⟨(mul_pos (sub_pos.mpr ht) (hpos t (ht.le.trans hy))).ne', ht.le⟩
  · have hn : ∀ᵐ t ∂volume.restrict (Iic y), 0 ≤ h0 t := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      exact (hpos t (ht.trans hy)).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn
      (hh0.mono_set (Iic_subset_Iic.mpr hy))).2
    apply hm.trans_le (measure_mono ?_)
    intro t ht
    exact ⟨(hpos t (ht.le.trans hy)).ne', ht.le⟩

/-- Actual Green integrability and BOTH compatible within jets for a merely
ray-continuous forcing. The canonical globally continuous theorem is applied
to a local min extension and removed on the whole admitted left ray. -/
theorem green_integrable_jets_of_continuousOn {b : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Iic b))
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b)) :
    ∀ x ∈ Iic b,
      IntegrableOn (fun t : ℝ => (x - t) * h t) (Iic x) ∧
      HasDerivWithinAt (fun y : ℝ => ∫ t : ℝ in Iic y, (y - t) * h t)
        (∫ t : ℝ in Iic x, h t) (Iic b) x ∧
      HasDerivWithinAt (fun y : ℝ => ∫ t : ℝ in Iic y, h t) (h x) (Iic b) x := by
  let r : ℝ → Iic b := fun t => ⟨min t b, mem_Iic.mpr (min_le_right t b)⟩
  let H : ℝ → ℝ := fun t => h (min t b)
  have hr : Continuous r := (continuous_id.min continuous_const).subtype_mk _
  have hH : Continuous H := by
    apply (hc.domRestrict.comp hr).congr
    intro t
    rfl
  have hiH : IntegrableOn H (Iic b) := by
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [H, min_eq_left ht]
  have hitH : IntegrableOn (fun t : ℝ => t * H t) (Iic b) := by
    apply hth.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [H, min_eq_left ht]
  intro x hx
  have hd := LeftlineMagneticGreen.green_integrable_jets hH hiH hitH x hx
  have heqInt : (∫ t : ℝ in Iic x, H t) = ∫ t : ℝ in Iic x, h t := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    simp only [H, min_eq_left (ht.trans hx)]
  have hHx : H x = h x := by simp only [H, min_eq_left hx]
  rw [heqInt, hHx] at hd
  refine ⟨green_kernel_integrableOn hh hth hx, ?_, ?_⟩
  · apply hd.2.1.congr_of_mem ?_ hx
    intro y hy
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    simp only [H, min_eq_left (ht.trans hy)]
  · apply hd.2.2.congr_of_mem ?_ hx
    intro y hy
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    simp only [H, min_eq_left (ht.trans hy)]

/-- A genuine continuous forcing dominated in position by an actual moment
weight has actual zeroth and first absolute moments. No weighted derivative
or norm membership is a premise. -/
theorem dominated_moments_integrableOn {b N : ℝ} {h0 g : ℝ → ℝ}
    (hN : 0 ≤ N) (hc : ContinuousOn g (Iic b))
    (hh0 : IntegrableOn h0 (Iic b))
    (hth0 : IntegrableOn (fun t : ℝ => t * h0 t) (Iic b))
    (hbound : ∀ t ∈ Iic b, |g t| ≤ N * h0 t) :
    IntegrableOn g (Iic b) ∧ IntegrableOn (fun t : ℝ => t * g t) (Iic b) := by
  constructor
  · apply (hh0.abs.const_mul N).mono' (hc.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs]
    exact (hbound t ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hN)
  · have hcg : ContinuousOn (fun t : ℝ => t * g t) (Iic b) := by
      apply (continuousOn_id.mul hc).congr
      intro t ht
      simp only [Pi.mul_apply, id_eq]
    apply (hth0.abs.const_mul N).mono'
      (hcg.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    change |t * g t| ≤ N * |t * h0 t|
    calc
      |t * g t| = |t| * |g t| := abs_mul _ _
      _ ≤ |t| * (N * h0 t) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (abs_nonneg _)
      _ ≤ |t| * (N * |h0 t|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self _) hN) (abs_nonneg _)
      _ = N * |t * h0 t| := by rw [abs_mul]; ring

/-- The inverse-distance coefficient comparison produces actual r moments
and actual forcing moments, before any magnetic weighted quotient is used. -/
theorem coupling_and_forcing_moments {Y C M B : ℝ} {h0 r h : ℝ → ℝ}
    (hY : 0 < Y) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h0pos : ∀ t ∈ Iic (-Y), 0 < h0 t)
    (hh0 : IntegrableOn h0 (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * h0 t) (Iic (-Y)))
    (hcr : ContinuousOn r (Iic (-Y))) (hch : ContinuousOn h (Iic (-Y)))
    (hr0 : ∀ t ∈ Iic (-Y), 0 ≤ r t)
    (hr : ∀ t ∈ Iic (-Y), r t ≤ (C / |t|) * h0 t)
    (hh : ∀ t ∈ Iic (-Y), |h t| ≤ M * h0 t + B * r t) :
    IntegrableOn r (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => t * r t) (Iic (-Y)) ∧
      IntegrableOn h (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => t * h t) (Iic (-Y)) := by
  have hrY : ∀ t ∈ Iic (-Y), r t ≤ (C / Y) * h0 t := by
    intro t ht
    have htle : t ≤ -Y := ht
    have ht0 : t ≤ 0 := ht.trans (neg_nonpos.mpr hY.le)
    have hYt : Y ≤ |t| := by
      rw [abs_of_nonpos ht0]
      simpa only [neg_neg] using neg_le_neg htle
    exact (hr t ht).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC hY hYt) (h0pos t ht).le)
  have hir := dominated_moments_integrableOn (div_nonneg hC hY.le) hcr hh0 hth0
    (fun t ht => by simpa only [abs_of_nonneg (hr0 t ht)] using hrY t ht)
  have hN : 0 ≤ M + C * B / Y := add_nonneg hM (div_nonneg (mul_nonneg hC hB) hY.le)
  have hbound : ∀ t ∈ Iic (-Y), |h t| ≤ (M + C * B / Y) * h0 t := by
    intro t ht
    calc
      |h t| ≤ M * h0 t + B * r t := hh t ht
      _ ≤ M * h0 t + B * ((C / Y) * h0 t) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrY t ht) hB)
      _ = _ := by ring
  have hih := dominated_moments_integrableOn hN hch hh0 hth0 hbound
  exact ⟨hir.1, hir.2, hih.1, hih.2⟩

/-- The same actual coefficient comparison gives BOTH raw Green estimates
with the pointwise small factor C/|y|, without a prior weighted magnetic bound. -/
theorem green_forcing_weight_bounds {Y C M B : ℝ} {h0 r h : ℝ → ℝ}
    (hY : 0 < Y) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h0pos : ∀ t ∈ Iic (-Y), 0 < h0 t)
    (hh0 : IntegrableOn h0 (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * h0 t) (Iic (-Y)))
    (hcr : ContinuousOn r (Iic (-Y))) (hch : ContinuousOn h (Iic (-Y)))
    (hr0 : ∀ t ∈ Iic (-Y), 0 ≤ r t)
    (hr : ∀ t ∈ Iic (-Y), r t ≤ (C / |t|) * h0 t)
    (hh : ∀ t ∈ Iic (-Y), |h t| ≤ M * h0 t + B * r t) :
    ∀ y ∈ Iic (-Y),
      |∫ t : ℝ in Iic y, (y - t) * h t| ≤
        (M + C * B / |y|) * (∫ t : ℝ in Iic y, (y - t) * h0 t) ∧
      |∫ t : ℝ in Iic y, h t| ≤
        (M + C * B / |y|) * (∫ t : ℝ in Iic y, h0 t) := by
  have hi := coupling_and_forcing_moments hY hC hM hB h0pos hh0 hth0 hcr hch hr0 hr hh
  intro y hy
  have hyneg : y < 0 := hy.trans_lt (neg_neg_of_pos hY)
  have hyabs : 0 < |y| := abs_pos.mpr hyneg.ne
  let N : ℝ := M + C * B / |y|
  have hbound : ∀ t ∈ Iic y, |h t| ≤ N * h0 t := by
    intro t ht
    have htY : t ≤ -Y := ht.trans hy
    have htneg : t < 0 := ht.trans_lt hyneg
    have hyt : |y| ≤ |t| := by
      rw [abs_of_neg hyneg, abs_of_neg htneg]
      exact neg_le_neg ht
    have hrY : r t ≤ (C / |y|) * h0 t := (hr t htY).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hyabs hyt) (h0pos t htY).le)
    calc
      |h t| ≤ M * h0 t + B * r t := hh t htY
      _ ≤ M * h0 t + B * ((C / |y|) * h0 t) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hrY hB)
      _ = _ := by dsimp only [N]; ring
  constructor
  · have hmajor := (green_kernel_integrableOn hh0 hth0 hy).const_mul N
    have hactual := green_kernel_integrableOn hi.2.2.1 hi.2.2.2 hy
    have hb : ∀ᵐ t ∂volume.restrict (Iic y),
        ‖(y - t) * h t‖ ≤ N * ((y - t) * h0 t) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht)]
      calc
        (y - t) * |h t| ≤ (y - t) * (N * h0 t) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (sub_nonneg.mpr ht)
        _ = _ := by ring
    have hg := (norm_integral_le_integral_norm
      (μ := volume.restrict (Iic y)) (fun t : ℝ => (y - t) * h t)).trans
        (integral_mono_ae hactual.norm hmajor hb)
    simpa only [N, Real.norm_eq_abs, integral_const_mul] using hg
  · have hmajor := (hh0.mono_set (Iic_subset_Iic.mpr hy)).const_mul N
    have hactual := hi.2.2.1.mono_set (Iic_subset_Iic.mpr hy)
    have hb : ∀ᵐ t ∂volume.restrict (Iic y), ‖h t‖ ≤ N * h0 t := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simpa only [Real.norm_eq_abs] using hbound t ht
    have hg := (norm_integral_le_integral_norm
      (μ := volume.restrict (Iic y)) h).trans (integral_mono_ae hactual.norm hmajor hb)
    simpa only [N, Real.norm_eq_abs, integral_const_mul] using hg

end GiantVortex.LeftlineMagneticWeightMembershipV1

end
