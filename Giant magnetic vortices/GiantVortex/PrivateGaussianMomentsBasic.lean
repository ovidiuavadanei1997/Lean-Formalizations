module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual positive-half-line Gaussian moments; all conclusions retain Y>0. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateGaussianMoments

@[expose] noncomputable def density (r b s : ℝ) : ℝ := s ^ r * exp (-b * s ^ 2)

@[expose] noncomputable def zeroth (r b Y : ℝ) : ℝ :=
  ∫ s : ℝ in Ici Y, density r b s

@[expose] noncomputable def first (r b Y : ℝ) : ℝ :=
  ∫ s : ℝ in Ici Y, (s - Y) * density r b s

theorem density_pos (r b : ℝ) {s : ℝ} (hs : 0 < s) : 0 < density r b s :=
  mul_pos (rpow_pos_of_pos hs r) (exp_pos _)

theorem density_continuousAt (r b : ℝ) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (density r b) s := by
  exact (continuousAt_id.rpow_const (Or.inl hs.ne')).mul (by fun_prop)

theorem density_continuousOn (r b : ℝ) : ContinuousOn (density r b) (Ioi 0) :=
  fun _ hs => (density_continuousAt r b hs).continuousWithinAt

theorem density_integrableOn (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    IntegrableOn (density r b) (Ici Y) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply integrable_of_isBigO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2)
  · exact fun s hs => (density_continuousAt r b (hY.trans_le hs)).continuousWithinAt
  · exact (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb r).isBigO

theorem density_shift (r b : ℝ) {s : ℝ} (hs : 0 < s) :
    density (r + 1) b s = s * density r b s := by
  dsimp only [density]
  rw [rpow_add hs, rpow_one]
  ring

theorem first_integrableOn (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    IntegrableOn (fun s => (s - Y) * density r b s) (Ici Y) := by
  apply ((density_integrableOn (r + 1) hb hY).sub
    ((density_integrableOn r hb hY).const_mul Y)).congr_fun
  · intro s hs
    dsimp only [Pi.sub_apply]
    rw [density_shift r b (hY.trans_le hs)]
    ring
  · exact measurableSet_Ici

theorem first_eq (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    first r b Y = zeroth (r + 1) b Y - Y * zeroth r b Y := by
  change (∫ s in Ici Y, (s - Y) * density r b s) =
    (∫ s in Ici Y, density (r + 1) b s) - Y * ∫ s in Ici Y, density r b s
  rw [← integral_const_mul, ← integral_sub
    (density_integrableOn (r + 1) hb hY) ((density_integrableOn r hb hY).const_mul Y)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro s hs
  change (s - Y) * density r b s = density (r + 1) b s - Y * density r b s
  rw [density_shift r b (hY.trans_le hs)]
  ring

theorem zeroth_pos (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    0 < zeroth r b Y := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ici Y)] density r b := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (density_pos r b (hY.trans_le hs)).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (density_integrableOn r hb hY)).2
  have heq : Function.support (density r b) ∩ Ici Y = Ici Y := by
    apply inter_eq_right.mpr
    intro s hs
    exact (density_pos r b (hY.trans_le hs)).ne'
  rw [heq]
  simp only [volume_Ici, ENNReal.zero_lt_top]

theorem first_pos (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    0 < first r b Y := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ici Y)] fun s => (s - Y) * density r b s := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact mul_nonneg (sub_nonneg.mpr hs) (density_pos r b (hY.trans_le hs)).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (first_integrableOn r hb hY)).2
  have hsub : Ioi Y ⊆ Function.support (fun s => (s - Y) * density r b s) ∩ Ici Y := by
    intro s hs
    exact ⟨(mul_pos (sub_pos.mpr hs) (density_pos r b (hY.trans hs))).ne', hs.le⟩
  exact lt_of_lt_of_le (by simp only [volume_Ioi, ENNReal.zero_lt_top]) (measure_mono hsub)

theorem zeroth_hasDerivAt (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    HasDerivAt (zeroth r b) (-density r b Y) Y := by
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl : IntervalIntegrable (density r b) volume Y Y)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (density_continuousOn r b) Y hY)
    (density_continuousAt r b hY)
  have hder := (hasDerivAt_const Y (zeroth r b Y)).sub hFTC
  simp only [zero_sub] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hY] with u hu
  have heq := intervalIntegral.integral_Ici_sub_Ici'
    (density_integrableOn r hb hY) (density_integrableOn r hb hu)
  change zeroth r b u = zeroth r b Y - ∫ s in Y..u, density r b s
  dsimp only [zeroth]
  linarith only [heq]

theorem zeroth_contDiffOn (r : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ 1 (zeroth r b) (Ioi 0) := by
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).2
  refine ⟨fun Y hY => (zeroth_hasDerivAt r hb hY).differentiableAt.differentiableWithinAt, ?_⟩
  apply (density_continuousOn r b).neg.congr
  intro Y hY
  exact ((zeroth_hasDerivAt r hb hY).hasDerivWithinAt.derivWithin
    (isOpen_Ioi.uniqueDiffOn Y hY))

theorem zeroth_hasDerivWithinAt_right (r : ℝ) {b Y : ℝ}
    (hb : 0 < b) (hY : 0 < Y) :
    HasDerivWithinAt (zeroth r b) (-density r b Y) (Ici Y) Y :=
  (zeroth_hasDerivAt r hb hY).hasDerivWithinAt

theorem zeroth_tendsto_zero (r : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (zeroth r b) atTop (𝓝 0) := by
  have hint := density_integrableOn r hb (by norm_num : (0 : ℝ) < 1)
  have hlim := (tendsto_integral_Ico_integral_Ici (1 : ℝ) hint tendsto_id).const_sub
    (zeroth r b 1)
  have hlim' : Tendsto (fun Y => zeroth r b 1 - ∫ s in Ico 1 Y, density r b s)
      atTop (𝓝 0) := by simpa only [zeroth, sub_self, id_eq] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  dsimp only [zeroth]
  have heq := intervalIntegral.integral_Ici_sub_Ici hint hY
  linarith only [heq]

theorem first_hasDerivAt (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    HasDerivAt (first r b) (-zeroth r b Y) Y := by
  have hder := (zeroth_hasDerivAt (r + 1) hb hY).sub
    ((hasDerivAt_id Y).mul (zeroth_hasDerivAt r hb hY))
  have hcoef : -density (r + 1) b Y - (1 * zeroth r b Y + Y * -density r b Y) =
      -zeroth r b Y := by rw [density_shift r b hY]; ring
  simp only [id_eq] at hder
  rw [hcoef] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hY] with u hu
  simpa only [Pi.sub_apply, Pi.mul_apply, id_eq] using first_eq r hb hu

theorem first_contDiffOn (r : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ 1 (first r b) (Ioi 0) := by
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).2
  refine ⟨fun Y hY => (first_hasDerivAt r hb hY).differentiableAt.differentiableWithinAt, ?_⟩
  apply (zeroth_contDiffOn r hb).continuousOn.neg.congr
  intro Y hY
  exact ((first_hasDerivAt r hb hY).hasDerivWithinAt.derivWithin
    (isOpen_Ioi.uniqueDiffOn Y hY))

theorem first_hasDerivWithinAt_right (r : ℝ) {b Y : ℝ}
    (hb : 0 < b) (hY : 0 < Y) :
    HasDerivWithinAt (first r b) (-zeroth r b Y) (Ici Y) Y :=
  (first_hasDerivAt r hb hY).hasDerivWithinAt

theorem first_le_shifted_zeroth (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    first r b Y ≤ zeroth (r + 1) b Y := by
  rw [first_eq r hb hY]
  exact sub_le_self _ (mul_nonneg hY.le (zeroth_pos r hb hY).le)

theorem first_tendsto_zero (r : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (first r b) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (zeroth_tendsto_zero (r + 1) hb)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact (first_pos r hb hY).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact first_le_shifted_zeroth r hb hY

end GiantVortex.PrivateGaussianMoments

end
