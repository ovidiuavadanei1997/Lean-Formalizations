module

public import GiantVortex.LeftlineModelFixedPointSharpComparisonV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-! The actual common-ray model positions: joint continuity is produced from
the continuous fixed-point family and the literal power-Gaussian weight.
No physical mode is selected by a definition. -/

public section

open Real Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineModelPositionFamilyV1

open PrivateWeberModelKernel LeftlineModelRowsV1 LeftlineActualModelOperatorV1
open LeftlineModelFixedPointFamilyV1 LeftlineModelFixedPointODEBridgeV1
open LeftlineModelFixedPointSharpComparisonV1

/-- Both the exponent and the negative input vary in this literal weight. -/
theorem continuous_model_weight {νlo νhi Y : ℝ} (hY : 0 < Y) :
    Continuous (fun p : Icc νlo νhi × Iic (-Y) => weight p.1 p.2) := by
  have hx : Continuous (fun p : Icc νlo νhi × Iic (-Y) => -(p.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).neg
  have ha : Continuous (fun p : Icc νlo νhi × Iic (-Y) => ((p.1 : ℝ) - 1) / 2) :=
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const).div_const 2
  have hn (p : Icc νlo νhi × Iic (-Y)) : -(p.2 : ℝ) ≠ 0 := by
    have ht : (p.2 : ℝ) < 0 := lt_of_le_of_lt p.2.property (neg_neg_of_pos hY)
    exact (neg_pos.mpr ht).ne'
  have hr := hx.rpow ha (fun p => Or.inl (hn p))
  have he : Continuous (fun p : Icc νlo νhi × Iic (-Y) =>
      Real.exp (-((p.2 : ℝ) ^ 2) / 4)) :=
    Real.continuous_exp.comp
      ((((continuous_subtype_val.comp continuous_snd).pow 2).neg).div_const (4 : ℝ))
  exact hr.mul he

/-- Evaluation of the produced BCF family is jointly continuous even though
both parameter and reflected spatial input vary. -/
theorem continuous_model_position {νlo νhi Y : ℝ} (hY : 0 < Y)
    (w : Icc νlo νhi → (Ici Y →ᵇ ℝ)) (hw : Continuous w) :
    Continuous (fun p : Icc νlo νhi × Iic (-Y) => weight p.1 p.2 *
      w p.1 ⟨-(p.2 : ℝ), by change Y ≤ -(p.2 : ℝ); simpa only [neg_neg] using neg_le_neg (show (p.2 : ℝ) ≤ -Y from p.2.property)⟩) := by
  have hr : Continuous (fun p : Icc νlo νhi × Iic (-Y) =>
      (⟨-(p.2 : ℝ), by change Y ≤ -(p.2 : ℝ); simpa only [neg_neg] using neg_le_neg (show (p.2 : ℝ) ≤ -Y from p.2.property)⟩ : Ici Y)) :=
    ((continuous_subtype_val.comp continuous_snd).neg).subtype_mk _
  have hev : Continuous (fun p : Icc νlo νhi × Iic (-Y) => w p.1
      ⟨-(p.2 : ℝ), by change Y ≤ -(p.2 : ℝ); simpa only [neg_neg] using neg_le_neg (show (p.2 : ℝ) ≤ -Y from p.2.property)⟩) :=
    continuous_eval.comp ((hw.comp continuous_fst).prodMk hr)
  exact (continuous_model_weight hY).mul hev

/-- Actual model positions on one common ray, with full ODE characterization,
normalization, positivity and common comparison bounds. All family and ODE
witnesses are produced internally from the contracting source operator. -/
theorem exists_jointly_continuous_normalized_model_positions {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ)) :
    ∃ D : Icc νlo νhi → C(Iic (-Y), ℝ),
      Continuous (fun p : Icc νlo νhi × Iic (-Y) => D p.1 p.2) ∧
      ∀ ν : Icc νlo νhi,
        (∃ E : C(Iic (-Y), ℝ), ∀ x : Iic (-Y),
          HasDerivWithinAt (fun t : ℝ => D ν ⟨min t (-Y), min_le_right t (-Y)⟩)
            (E x) (Iic (-Y)) (x : ℝ) ∧
          HasDerivWithinAt (fun t : ℝ => E ⟨min t (-Y), min_le_right t (-Y)⟩)
            (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D ν x) (Iic (-Y)) (x : ℝ)) ∧
        Tendsto (fun x : Iic (-Y) => D ν x / weight ν x)
          (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
        (∀ x : Iic (-Y), 0 < D ν x ∧
          (5 / 7 : ℝ) * weight ν x ≤ D ν x ∧
          D ν x ≤ (9 / 7 : ℝ) * weight ν x) := by
  obtain ⟨w, hw, _⟩ := existsUnique_continuous_model_family hνlo hwindow hY hcut hsmall
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hc := continuous_model_position hYpos w hw.1
  let D : Icc νlo νhi → C(Iic (-Y), ℝ) := fun ν =>
    ⟨fun x => weight ν x * w ν
      ⟨-(x : ℝ), by change Y ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -Y from x.property)⟩,
      hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨D, hc, ?_⟩
  intro ν
  obtain ⟨U, hU, hjets, hnorm, hpositive⟩ :=
    exists_normalized_raw_model_state_of_model_fixedPoint
      hνlo hwindow hY hcut hsmall ν (w ν) (hw.2.1 ν)
  have heq (x : Iic (-Y)) : D ν x = (U x).1 := (hU x).symm
  let E : C(Iic (-Y), ℝ) := ⟨fun x => (U x).2, U.continuous.snd⟩
  have hfun : (fun t : ℝ => D ν ⟨min t (-Y), min_le_right t (-Y)⟩) =
      (fun t : ℝ => (U ⟨min t (-Y), min_le_right t (-Y)⟩).1) := funext (fun t => heq _)
  refine ⟨⟨E, ?_⟩, ?_, ?_⟩
  · intro x
    rw [hfun, heq]
    exact hjets x
  · simpa only [heq] using hnorm
  · intro x
    have hx : (x : ℝ) < 0 := lt_of_le_of_lt x.property (neg_neg_of_pos hYpos)
    have hp := (model_fixedPoint_sharp_deviation hνlo hwindow hY hcut hsmall ν
      (w ν) (hw.2.1 ν)
      ⟨-(x : ℝ), by change Y ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -Y from x.property)⟩).2
    refine ⟨by rw [heq]; exact hpositive x, ?_, ?_⟩
    · with_unfolding_all simpa only [D, ContinuousMap.coe_mk, mul_comm] using mul_le_mul_of_nonneg_left hp.1 (weight_pos ν hx).le
    · with_unfolding_all simpa only [D, ContinuousMap.coe_mk, mul_comm] using mul_le_mul_of_nonneg_left hp.2 (weight_pos ν hx).le

end GiantVortex.LeftlineModelPositionFamilyV1

end
