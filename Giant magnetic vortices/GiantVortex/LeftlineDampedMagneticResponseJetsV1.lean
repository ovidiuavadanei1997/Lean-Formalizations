module

public import GiantVortex.LeftlineDampedMagneticGreenRowV1
public import GiantVortex.LeftlineMagneticGreen
public import GiantVortex.LeftlineGreenCompanionPrivateV1
public import GiantVortex.LeftlineModelRowsV1
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal Gaussian-damped magnetic response and its two actual Green
jets. Actual forcing moments precede reflection, translation and every
causal integral identity. No source solution or derivative is assumed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.DampedMagneticResponse

open WeberActualModelKernel DampedMagneticGreen

theorem damped_forcing_actual_moments {Y d : ℝ} (hd : 0 < d)
    (h0 : C(Iic (-Y), ℝ))
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (F : Ici Y →ᵇ ℝ) :
    let g : ℝ → ℝ := fun t => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
    Continuous g ∧ IntegrableOn g (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => t * g t) (Iic (-Y)) := by
  let g : ℝ → ℝ := fun t => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
  have hproj : Continuous (fun t : ℝ => projIci Y (-t)) :=
    (continuous_const.max continuous_id.neg).subtype_mk (fun t => le_max_left Y (-t))
  have he : Continuous (fun t : ℝ => exp (-d * t ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hgc : Continuous g :=
    ((clamp_continuous h0).mul he).mul (F.continuous.comp hproj)
  have hfac (t : ℝ) : ‖exp (-d * t ^ 2) * F (projIci Y (-t))‖ ≤ ‖F‖ := by
    have hExp : exp (-d * t ^ 2) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg t))
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    calc
      exp (-d * t ^ 2) * ‖F (projIci Y (-t))‖ ≤ exp (-d * t ^ 2) * ‖F‖ :=
        mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (exp_pos _).le
      _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right hExp (norm_nonneg F)
      _ = ‖F‖ := one_mul _
  have hg : IntegrableOn g (Iic (-Y)) := by
    apply (hh0.norm.const_mul ‖F‖).mono' hgc.aestronglyMeasurable
    filter_upwards [] with t
    change ‖g t‖ ≤ ‖F‖ * ‖clamp h0 t‖
    rw [show g t = clamp h0 t * (exp (-d * t ^ 2) * F (projIci Y (-t))) by dsimp only [g]; ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hfac t) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have htg : IntegrableOn (fun t : ℝ => t * g t) (Iic (-Y)) := by
    apply (hth0.norm.const_mul ‖F‖).mono' (continuous_id.mul hgc).aestronglyMeasurable
    filter_upwards [] with t
    change ‖t * g t‖ ≤ ‖F‖ * ‖t * clamp h0 t‖
    rw [show t * g t = (t * clamp h0 t) * (exp (-d * t ^ 2) * F (projIci Y (-t))) by dsimp only [g]; ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hfac t) (norm_nonneg _)).trans_eq (mul_comm _ _)
  exact ⟨hgc, hg, htg⟩

theorem damped_row_integral_eq_green {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 < d)
    (h0 p : C(Iic (-Y), ℝ)) (hp : ∀ z, 0 < p z)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (F : Ici Y →ᵇ ℝ) (r : Ici Y) :
    let g : ℝ → ℝ := fun t => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
    IntegrableOn (fun t : ℝ => dampedMagneticRow hY h0 p hp d r (projIci 0 t) *
      F (projIci Y (Y + t))) (Ici 0) ∧
      clamp p (-(r : ℝ)) * (∫ t : ℝ in Ici 0,
        dampedMagneticRow hY h0 p hp d r (projIci 0 t) * F (projIci Y (Y + t))) =
        ∫ t : ℝ in Iic (-(r : ℝ)), (-(r : ℝ) - t) * g t ∧
      (∫ t : ℝ in Iic (-(r : ℝ)), (-(r : ℝ) - t) * g t) / clamp p (-(r : ℝ)) =
        ∫ t : ℝ in Ici 0, dampedMagneticRow hY h0 p hp d r (projIci 0 t) *
          F (projIci Y (Y + t)) := by
  let g : ℝ → ℝ := fun t => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
  have hg := damped_forcing_actual_moments hd h0 hh0 hth0 F
  have hyr : -(r : ℝ) ≤ -Y := neg_le_neg r.property
  let f : ℝ → ℝ := fun s => max (-(r : ℝ) - s) 0 * g s
  have hgreen := LeftlineMagneticGreenCompanion.green_kernel_integrableOn hg.2.1 hg.2.2 hyr
  have heq : f = (Iic (-(r : ℝ))).indicator (fun s : ℝ => (-(r : ℝ) - s) * g s) := by
    funext s
    by_cases hs : s ≤ -(r : ℝ)
    · rw [indicator_of_mem (s := Iic (-(r : ℝ))) hs]
      exact congrArg (fun z => z * g s) (max_eq_left (sub_nonneg.mpr hs))
    · rw [indicator_of_notMem (s := Iic (-(r : ℝ))) hs]
      change max (-(r : ℝ) - s) 0 * g s = 0
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hs)), zero_mul]
  have hf : IntegrableOn f (Iic (-Y)) := by
    rw [heq]
    exact ((integrable_indicator_iff measurableSet_Iic).2 hgreen).integrableOn
  have hneg : IntegrableOn (fun s : ℝ => f (-s)) (Ici Y) := hf.comp_neg_Ici
  have hshift : IntegrableOn (fun t : ℝ => f (-(Y + t))) (Ici 0) :=
    LeftlineModelRowsV1.integrableOn_Ici_add_left Y 0 (by simpa only [add_zero] using hneg)
  have hpn : clamp p (-(r : ℝ)) ≠ 0 := (clamp_pos p hp _).ne'
  have hpoint (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      dampedMagneticRow hY h0 p hp d r (projIci 0 t) * F (projIci Y (Y + t)) =
        f (-(Y + t)) / clamp p (-(r : ℝ)) := by
    have htproj : ((projIci (0 : ℝ) t : Ici (0 : ℝ)) : ℝ) = t := max_eq_right ht
    dsimp only [dampedMagneticRow, f, g]
    rw [htproj, neg_neg, neg_sq]
    have ha : -(r : ℝ) - -(Y + t) = Y + t - (r : ℝ) := by ring
    rw [ha]
    ring
  have hrow : IntegrableOn (fun t : ℝ =>
      dampedMagneticRow hY h0 p hp d r (projIci 0 t) * F (projIci Y (Y + t))) (Ici 0) := by
    have hdiv : IntegrableOn (fun t : ℝ => f (-(Y + t)) / clamp p (-(r : ℝ))) (Ici 0) :=
      hshift.div_const _
    apply hdiv.congr_fun ?_ measurableSet_Ici
    intro t ht
    exact (hpoint t ht).symm
  have hcausal : (∫ s : ℝ in Iic (-Y), f s) =
      ∫ s : ℝ in Iic (-(r : ℝ)), (-(r : ℝ) - s) * g s := by
    rw [heq, setIntegral_indicator measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr hyr)]
  have htransport : (∫ t : ℝ in Ici 0, f (-(Y + t))) =
      ∫ s : ℝ in Iic (-(r : ℝ)), (-(r : ℝ) - s) * g s := by
    calc
      _ = ∫ s : ℝ in Ici Y, f (-s) := by
        simpa only [add_zero] using LeftlineModelRowsV1.integral_Ici_add_left (fun s : ℝ => f (-s)) Y 0
      _ = ∫ s : ℝ in Iic (-Y), f s := by
        rw [integral_Ici_eq_integral_Ioi]
        exact integral_comp_neg_Ioi Y f
      _ = _ := hcausal
  have hvalue : (∫ t : ℝ in Ici 0,
      dampedMagneticRow hY h0 p hp d r (projIci 0 t) * F (projIci Y (Y + t))) =
      (∫ s : ℝ in Iic (-(r : ℝ)), (-(r : ℝ) - s) * g s) / clamp p (-(r : ℝ)) := by
    calc
      _ = ∫ t : ℝ in Ici 0, f (-(Y + t)) / clamp p (-(r : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ici hpoint
      _ = (∫ t : ℝ in Ici 0, f (-(Y + t))) / clamp p (-(r : ℝ)) := integral_div _ _
      _ = _ := by rw [htransport]
  refine ⟨hrow, ?_, hvalue.symm⟩
  rw [hvalue]
  exact mul_div_cancel₀ _ hpn

theorem exists_actual_magnetic_response_jets {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 < d)
    (h0 p : C(Iic (-Y), ℝ)) (hp : ∀ z, 0 < p z)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (F : Ici Y →ᵇ ℝ) :
    let g : ℝ → ℝ := fun t => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
    ∃ G Gp : C(Iic (-Y), ℝ),
      Tendsto G (comap (fun y : Iic (-Y) => (y : ℝ)) atBot) (𝓝 (0 : ℝ)) ∧
      Tendsto Gp (comap (fun y : Iic (-Y) => (y : ℝ)) atBot) (𝓝 (0 : ℝ)) ∧
      ∀ y : Iic (-Y),
      G y = (∫ t : ℝ in Iic y.val, (y.val - t) * g t) ∧
      Gp y = (∫ t : ℝ in Iic y.val, g t) ∧
      HasDerivWithinAt (clamp G) (Gp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp Gp) (g y.val) (Iic (-Y)) y.val ∧
      G y / p y = (∫ t : ℝ in Ici 0,
        dampedMagneticRow hY h0 p hp d (projIci Y (-y.val)) (projIci 0 t) *
          F (projIci Y (Y + t))) := by
  let g : ℝ → ℝ := fun t => clamp h0 t * exp (-d * t ^ 2) * F (projIci Y (-t))
  have hg := damped_forcing_actual_moments hd h0 hh0 hth0 F
  have hjets := LeftlineMagneticGreen.green_integrable_jets hg.1 hg.2.1 hg.2.2
  have hGc : ContinuousOn (fun y : ℝ => ∫ t : ℝ in Iic y, (y - t) * g t) (Iic (-Y)) :=
    fun y hy => (hjets y hy).2.1.continuousWithinAt
  have hGpc : ContinuousOn (fun y : ℝ => ∫ t : ℝ in Iic y, g t) (Iic (-Y)) :=
    fun y hy => (hjets y hy).2.2.continuousWithinAt
  let G : C(Iic (-Y), ℝ) :=
    ⟨fun y => ∫ t : ℝ in Iic y.val, (y.val - t) * g t, hGc.domRestrict⟩
  let Gp : C(Iic (-Y), ℝ) :=
    ⟨fun y => ∫ t : ℝ in Iic y.val, g t, hGpc.domRestrict⟩
  refine ⟨G, Gp, ?_, ?_, ?_⟩
  · exact (LeftlineMagneticGreenCompanion.green_tendsto_zero hg.2.1 hg.2.2).comp tendsto_comap
  · exact (LeftlineMagneticGreenCompanion.cumulative_tendsto_zero hg.2.1).comp tendsto_comap
  intro y
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · apply (hjets y y.property).2.1.congr_of_mem ?_ y.property
    intro t ht
    rw [clamp_apply G ht]
    rfl
  · apply (hjets y y.property).2.2.congr_of_mem ?_ y.property
    intro t ht
    rw [clamp_apply Gp ht]
    rfl
  · have hyr : Y ≤ -(y : ℝ) := by
      simpa only [neg_neg] using neg_le_neg y.property
    let r : Ici Y := ⟨-(y : ℝ), hyr⟩
    have hb := damped_row_integral_eq_green hY hd h0 p hp hh0 hth0 F r
    have hproj : projIci Y (-(y : ℝ)) = r := projIci_of_mem hyr
    change (∫ t : ℝ in Iic y.val, (y.val - t) * g t) / p y = _
    rw [hproj]
    simpa only [r, neg_neg, clamp_apply p y.property] using hb.2.2

end GiantVortex.DampedMagneticResponse

end
