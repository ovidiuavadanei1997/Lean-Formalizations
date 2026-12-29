module

public import GiantVortex.LeftlineUniformModelKernelContinuityV1
public import GiantVortex.PrivateWeberActualIntegrals
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual unweighted source-model rows after reflection and input translation.
There is no output-square prefactor and no fourth-power input denominator.
The new functions below are literal arithmetic/kernel expressions, not selected
model solutions or theorem-shaped assumption packages. -/

public section

open Real Set MeasureTheory Filter

namespace GiantVortex.LeftlineModelRowsV1

open PrivateWeberVolterra PrivateWeberActualIntegrals

/-- Elementary polynomial bound for the literal coefficient on a positive window. -/
@[expose] noncomputable def coefficientBound (νhi : ℝ) : ℝ := (νhi + 1) * (νhi + 3) / 4

/-- The exact unweighted model row with input r=Y+t. -/
@[expose] noncomputable def shiftedModelRow (ν Y : ℝ) (y : Ici Y) (t : ℝ) : ℝ :=
  -modelCoefficient ν * reflectedKernel ν (y : ℝ) (Y + t) / (Y + t) ^ 2

theorem coefficientBound_nonneg {νhi : ℝ} (hνhi : 0 ≤ νhi) :
    0 ≤ coefficientBound νhi := by
  exact div_nonneg (mul_nonneg (by linarith only [hνhi])
    (by linarith only [hνhi])) (by norm_num)

theorem abs_modelCoefficient_le {νlo νhi ν : ℝ} (hνlo : 0 < νlo)
    (hν : ν ∈ Icc νlo νhi) :
    |modelCoefficient ν| ≤ coefficientBound νhi := by
  have hνpos : 0 < ν := hνlo.trans_le hν.1
  have hνhi : 0 < νhi := hνpos.trans_le hν.2
  have h1 : |ν - 1| ≤ νhi + 1 :=
    abs_le.mpr ⟨by linarith only [hνpos, hνhi], by linarith only [hν.2]⟩
  have h3 : |ν - 3| ≤ νhi + 3 :=
    abs_le.mpr ⟨by linarith only [hνpos, hνhi], by linarith only [hν.2]⟩
  have hp := mul_le_mul h1 h3 (abs_nonneg (ν - 3))
    (show 0 ≤ νhi + 1 by linarith only [hνhi])
  have he : |modelCoefficient ν| = |ν - 1| * |ν - 3| / 4 := by
    rw [modelCoefficient,
      show ((ν - 1) / 2) * (((ν - 1) / 2) - 1) = (ν - 1) * (ν - 3) / 4 by ring,
      abs_div, abs_mul]
    norm_num
  rw [he]
  dsimp only [coefficientBound]
  linarith only [hp]

/-- The source causal region includes the zero diagonal. -/
theorem shiftedModelRow_zero_of_le {ν Y t : ℝ} (y : Ici Y)
    (ht : t ≤ (y : ℝ) - Y) : shiftedModelRow ν Y y t = 0 := by
  have hle : Y + t ≤ (y : ℝ) := by linarith only [ht]
  by_cases he : Y + t = (y : ℝ)
  · simp only [shiftedModelRow, he, reflectedKernel_diagonal, mul_zero, zero_div]
  · have hlt : Y + t < (y : ℝ) := lt_of_le_of_ne hle he
    simp only [shiftedModelRow, reflectedKernel_zero_of_lt ν hlt, mul_zero, zero_div]

theorem continuous_shiftedModelRow {Y : ℝ} (hY : 0 < Y) :
    Continuous (fun p : ℝ × (Ici Y × Ici (0 : ℝ)) =>
      shiftedModelRow p.1 Y p.2.1 (p.2.2 : ℝ)) := by
  have ht : Continuous (fun p : ℝ × (Ici Y × Ici (0 : ℝ)) =>
      Y + (p.2.2 : ℝ)) := continuous_const.add
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hr : Continuous (fun p : ℝ × (Ici Y × Ici (0 : ℝ)) =>
      (⟨Y + (p.2.2 : ℝ), le_add_of_nonneg_right p.2.2.property⟩ : Ici Y)) :=
    ht.subtype_mk _
  have hm : Continuous (fun p : ℝ × (Ici Y × Ici (0 : ℝ)) =>
      (p.1, (p.2.1, (⟨Y + (p.2.2 : ℝ), le_add_of_nonneg_right p.2.2.property⟩ : Ici Y)))) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hr)
  have hk := (LeftlineUniformModelKernelContinuityV1.actual_kernel_parameter_joint_continuous hY).comp hm
  have hb : Continuous (fun p : ℝ × (Ici Y × Ici (0 : ℝ)) =>
      -modelCoefficient p.1) := by
    unfold modelCoefficient
    fun_prop
  have hn : ∀ p : ℝ × (Ici Y × Ici (0 : ℝ)),
      (Y + (p.2.2 : ℝ)) ^ 2 ≠ 0 := fun p =>
    pow_ne_zero 2 (hY.trans_le (le_add_of_nonneg_right p.2.2.property)).ne'
  apply ((hb.mul hk).div (ht.pow 2) hn).congr
  intro p
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply, shiftedModelRow, reflectedKernel]

theorem abs_shiftedModelRow_le {νlo νhi Y : ℝ} (hνlo : 0 < νlo)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν : Icc νlo νhi) (y : Ici Y) {t : ℝ} (ht : 0 ≤ t) :
    |shiftedModelRow ν Y y t| ≤ 2 * coefficientBound νhi / (Y + t) ^ 3 := by
  have hνpos : 0 < (ν : ℝ) := hνlo.trans_le ν.property.1
  have hB : 0 ≤ coefficientBound νhi := coefficientBound_nonneg
    (hνpos.le.trans ν.property.2)
  have hk := reflectedKernel_over_square_bounds hνpos hY
    (show 2 * (ν : ℝ) ≤ Y ^ 2 by linarith only [ν.property.2, hcut])
    y.property (le_add_of_nonneg_right ht)
  have hb := abs_modelCoefficient_le hνlo ν.property
  rw [shiftedModelRow, mul_div_assoc, abs_mul, abs_neg, abs_of_nonneg hk.1]
  calc
    |modelCoefficient (ν : ℝ)| *
        (reflectedKernel (ν : ℝ) (y : ℝ) (Y + t) / (Y + t) ^ 2) ≤
        coefficientBound νhi * (2 / (Y + t) ^ 3) :=
      mul_le_mul hb hk.2 hk.1 hB
    _ = _ := by ring

private theorem translated_indicator (f : ℝ → ℝ) (Y T : ℝ) :
    (fun t => (Ici (Y + T)).indicator f (Y + t)) =
      (Ici T).indicator (fun t => f (Y + t)) := by
  classical
  funext t
  by_cases ht : T ≤ t
  · have hst : Y + T ≤ Y + t := by linarith only [ht]
    have hstMem : Y + t ∈ Ici (Y + T) := mem_Ici.mpr hst
    have htMem : t ∈ Ici T := mem_Ici.mpr ht
    rw [indicator_of_mem hstMem, indicator_of_mem htMem]
  · have hst : ¬Y + T ≤ Y + t := by
      intro h
      exact ht (by linarith only [h])
    have hstMem : Y + t ∉ Ici (Y + T) := fun h => hst (mem_Ici.mp h)
    have htMem : t ∉ Ici T := fun h => ht (mem_Ici.mp h)
    rw [indicator_of_notMem hstMem, indicator_of_notMem htMem]

/-- Translation has Jacobian one and preserves the actual half-line integral. -/
theorem integral_Ici_add_left (f : ℝ → ℝ) (Y T : ℝ) :
    (∫ t : ℝ in Ici T, f (Y + t)) = ∫ r : ℝ in Ici (Y + T), f r := by
  calc
    (∫ t : ℝ in Ici T, f (Y + t)) =
        ∫ t : ℝ, (Ici T).indicator (fun t => f (Y + t)) t :=
      (integral_indicator measurableSet_Ici).symm
    _ = ∫ t : ℝ, (Ici (Y + T)).indicator f (Y + t) := by
      rw [translated_indicator]
    _ = ∫ r : ℝ, (Ici (Y + T)).indicator f r := integral_add_left_eq_self _ Y
    _ = ∫ r : ℝ in Ici (Y + T), f r := integral_indicator measurableSet_Ici

theorem integrableOn_Ici_add_left {f : ℝ → ℝ} (Y T : ℝ)
    (hf : IntegrableOn f (Ici (Y + T))) :
    IntegrableOn (fun t => f (Y + t)) (Ici T) := by
  have hi := (hf.integrable_indicator measurableSet_Ici).comp_add_left Y
  rw [translated_indicator] at hi
  exact (integrable_indicator_iff measurableSet_Ici).1 hi

/-- The exact majorant has an actual finite tail mass, with constants before
all parameters and output points. -/
theorem shifted_cubic_majorant {Y T B : ℝ} (hY : 0 < Y) (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ => 2 * B / (Y + t) ^ 3) (Ici T) ∧
      (∫ t : ℝ in Ici T, 2 * B / (Y + t) ^ 3) = B / (Y + T) ^ 2 := by
  have hYT : 0 < Y + T := add_pos_of_pos_of_nonneg hY hT
  have hi := integrableOn_Ici_add_left Y T
    ((two_over_cube_integrableOn hYT).const_mul B)
  constructor
  · convert hi using 1; funext t; ring
  · calc
      (∫ t : ℝ in Ici T, 2 * B / (Y + t) ^ 3) =
          ∫ t : ℝ in Ici (Y + T), 2 * B / t ^ 3 :=
        integral_Ici_add_left (fun t => 2 * B / t ^ 3) Y T
      _ = B * ∫ t : ℝ in Ici (Y + T), 2 / t ^ 3 := by
        rw [← integral_const_mul]
        congr 1
        funext t
        ring
      _ = _ := by rw [integral_two_over_cube_Ici hYT]; ring

/-- Every actual model row is integrable, and every input tail has the SAME
explicit cubic-mass bound independently of the parameter and output point. -/
theorem shiftedModelRow_integrable_and_tail {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν : Icc νlo νhi) (y : Ici Y) :
    IntegrableOn (shiftedModelRow ν Y y) (Ici (0 : ℝ)) ∧
      ∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun t => |shiftedModelRow ν Y y t|) (Ici T) ∧
        (∫ t : ℝ in Ici T, |shiftedModelRow ν Y y t|) ≤
          coefficientBound νhi / (Y + T) ^ 2 := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hc : ContinuousOn (shiftedModelRow ν Y y) (Ici (0 : ℝ)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_shiftedModelRow hYpos).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hg := (shifted_cubic_majorant (B := coefficientBound νhi)
    hYpos (show (0 : ℝ) ≤ 0 by rfl)).1
  have hi : IntegrableOn (shiftedModelRow ν Y y) (Ici (0 : ℝ)) := by
    apply hg.mono' (hc.aestronglyMeasurable measurableSet_Ici)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simpa only [Real.norm_eq_abs] using abs_shiftedModelRow_le hνlo hY hcut ν y ht
  refine ⟨hi, ?_⟩
  intro T hT
  have hiT := hi.mono_set (Ici_subset_Ici.mpr hT)
  have habs : IntegrableOn (fun t => |shiftedModelRow ν Y y t|) (Ici T) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hiT.norm
  have hgT := shifted_cubic_majorant (B := coefficientBound νhi) hYpos hT
  refine ⟨habs, ?_⟩
  calc
    (∫ t : ℝ in Ici T, |shiftedModelRow ν Y y t|) ≤
        ∫ t : ℝ in Ici T, 2 * coefficientBound νhi / (Y + t) ^ 3 := by
      apply setIntegral_mono_on habs hgT.1 measurableSet_Ici
      intro t ht
      exact abs_shiftedModelRow_le hνlo hY hcut ν y (hT.trans ht)
    _ = _ := hgT.2

/-- The actual model input tails are uniformly small before choosing a
parameter or an output point; no row-continuity assumption is used. -/
theorem exists_uniform_model_input_tail {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (ν : Icc νlo νhi) (y : Ici Y),
      (∫ t : ℝ in Ici T, |shiftedModelRow ν Y y t|) < ε := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hB : 0 ≤ coefficientBound νhi :=
    coefficientBound_nonneg (hνlo.le.trans hwindow)
  let T : ℝ := 1 + Real.sqrt (coefficientBound νhi / ε)
  have hs : 0 ≤ Real.sqrt (coefficientBound νhi / ε) := Real.sqrt_nonneg _
  have hT1 : 1 ≤ T := by dsimp only [T]; linarith only [hs]
  have hT : 0 ≤ T := zero_le_one.trans hT1
  have hr : 0 < Y + T := add_pos_of_pos_of_nonneg hYpos hT
  have hroot : Real.sqrt (coefficientBound νhi / ε) < Y + T := by
    dsimp only [T]
    linarith only [hYpos]
  have hsq : coefficientBound νhi / ε < (Y + T) ^ 2 := by
    calc
      coefficientBound νhi / ε = Real.sqrt (coefficientBound νhi / ε) ^ 2 :=
        (Real.sq_sqrt (div_nonneg hB hε.le)).symm
      _ < (Y + T) ^ 2 := (sq_lt_sq₀ hs hr.le).2 hroot
  have hsmall : coefficientBound νhi / (Y + T) ^ 2 < ε := by
    apply (div_lt_iff₀ (sq_pos_of_pos hr)).2
    have hb := (div_lt_iff₀ hε).1 hsq
    linarith only [hb]
  refine ⟨T, hT1, ?_⟩
  intro ν y
  exact ((shiftedModelRow_integrable_and_tail hνlo hY hcut ν y).2 T hT).2.trans_lt hsmall

end GiantVortex.LeftlineModelRowsV1

end
