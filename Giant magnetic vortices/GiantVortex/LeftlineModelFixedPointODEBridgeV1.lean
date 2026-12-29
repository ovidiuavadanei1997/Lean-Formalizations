module

public import GiantVortex.LeftlineModelOperatorUnshiftedV1
public import GiantVortex.LeftlineModelFixedPointFamilyV1
public import GiantVortex.PrivateWeberStateBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The produced O2 estimate turns the unweighted fixed point into the
actual bounded weighted correction. Existing Volterra calculus then produces
both actual ODE jets; they are not hypotheses of this bridge. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineModelFixedPointODEBridgeV1

open PrivateWeberVolterra PrivateWeberVolterraFixedPoint
open PrivateWeberModelKernel PrivateWeberAuxiliaryModelJet PrivateWeberRawReflection
open LeftlineModelRowsV1 LeftlineActualModelOperatorV1
open LeftlineModelOperatorUnshiftedV1 LeftlineModelFixedPointFamilyV1

/-- The source's scaled correction is genuinely bounded because the actual
unweighted equation produces the O2 bound. Its weighted equation is derived
from the same literal improper integral. -/
theorem exists_weighted_correction_of_model_fixedPoint {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ))
    (ν : Icc νlo νhi) (w : Ici Y →ᵇ ℝ)
    (hw : w = 1 + modelOperator hνlo hwindow hY hcut ν w) :
    ∃ F : Ici Y →ᵇ ℝ,
      (∀ r : Ici Y, F r = (r : ℝ) ^ 2 * (w r - 1)) ∧
      F = affineVolterra (hνlo.trans_le ν.property.1) hY
        (show 2 * (ν : ℝ) ≤ Y ^ 2 from
          (mul_le_mul_of_nonneg_left ν.property.2 (by norm_num)).trans hcut) F := by
  have hB : 0 ≤ coefficientBound νhi := coefficientBound_nonneg (hνlo.le.trans hwindow)
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hbound (r : Ici Y) :
      ‖(r : ℝ) ^ 2 * (w r - 1)‖ ≤ 4 * coefficientBound νhi / 3 := by
    have hr : (r : ℝ) ≠ 0 := (hYpos.trans_le r.property).ne'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      (r : ℝ) ^ 2 * |w r - 1| ≤
          (r : ℝ) ^ 2 * (4 * coefficientBound νhi / (3 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (model_fixedPoint_pointwise_bounds hνlo hwindow hY hcut hsmall ν w hw r).1
          (sq_nonneg _)
      _ = _ := by field_simp [hr]
  let F : Ici Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r : Ici Y => (r : ℝ) ^ 2 * (w r - 1))
    ((continuous_subtype_val.pow 2).mul (w.continuous.sub continuous_const))
    (4 * coefficientBound νhi / 3) hbound
  have hF (r : Ici Y) : F r = (r : ℝ) ^ 2 * (w r - 1) := rfl
  have hνpos : 0 < (ν : ℝ) := hνlo.trans_le ν.property.1
  have hcutν : 2 * (ν : ℝ) ≤ Y ^ 2 :=
    (mul_le_mul_of_nonneg_left ν.property.2 (by norm_num)).trans hcut
  refine ⟨F, hF, ?_⟩
  apply BoundedContinuousFunction.ext
  intro r
  rw [affineVolterra_apply]
  have heq := congrArg (fun z : Ici Y →ᵇ ℝ => z r) hw
  change w r = 1 + modelOperator hνlo hwindow hY hcut ν w r at heq
  have hintegral :
      (∫ s : ℝ in Ici Y, reflectedKernel ν r s * extendRight Y w s / s ^ 2) =
      ∫ s : ℝ in Ici Y, reflectedKernel ν r s * (1 + extendRight Y F s / s ^ 2) / s ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro s hs
    have hsne : s ≠ 0 := (hYpos.trans_le hs).ne'
    dsimp only
    rw [extendRight_apply_of_le Y w s hs, extendRight_apply_of_le Y F s hs, hF]
    dsimp only
    field_simp [hsne]
    ring
  rw [modelOperator_apply_unshifted, hintegral] at heq
  have hvalue : w r - 1 = -modelCoefficient ν *
      ∫ s : ℝ in Ici Y, reflectedKernel ν r s *
        (1 + extendRight Y F s / s ^ 2) / s ^ 2 := by linarith only [heq]
  rw [hF, hvalue]
  ring

/-- The actual unweighted normalized ratio produces a genuine continuous
closed-ray model state with BOTH ODE jets and coefficient-one normalization.
In particular, the derivative and ODE assertions are proved from its equation. -/
theorem exists_normalized_raw_model_state_of_model_fixedPoint {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ))
    (ν : Icc νlo νhi) (w : Ici Y →ᵇ ℝ)
    (hw : w = 1 + modelOperator hνlo hwindow hY hcut ν w) :
    ∃ U : C(Iic (-Y), ℝ × ℝ),
      (∀ x : Iic (-Y), (U x).1 = weight ν x *
        w ⟨-(x : ℝ), by change Y ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -Y from x.property)⟩) ∧
      (∀ x : Iic (-Y),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-Y), min_le_right t (-Y)⟩).1)
          (U x).2 (Iic (-Y)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-Y), min_le_right t (-Y)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (U x).1) (Iic (-Y)) (x : ℝ)) ∧
      Tendsto (fun x : Iic (-Y) => (U x).1 / weight ν x)
        (comap (fun x : Iic (-Y) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
      (∀ x : Iic (-Y), 0 < (U x).1) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hνpos : 0 < (ν : ℝ) := hνlo.trans_le ν.property.1
  have hcutν : 2 * (ν : ℝ) ≤ Y ^ 2 :=
    (mul_le_mul_of_nonneg_left ν.property.2 (by norm_num)).trans hcut
  obtain ⟨F, hF, hfixed⟩ := exists_weighted_correction_of_model_fixedPoint
    hνlo hwindow hY hcut hsmall ν w hw
  obtain ⟨U, hform, hjets⟩ :=
    exists_raw_state_of_affineVolterra_fixedPoint hνpos hY hcutν F hfixed
  have hformula (x : Iic (-Y)) : (U x).1 = weight ν (x : ℝ) *
      (1 + F ⟨-(x : ℝ), by change Y ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -Y from x.property)⟩ /
        (x : ℝ) ^ 2) := by
    simpa only [auxiliaryJet_apply, neg_neg, neg_sq] using congrArg Prod.fst (hform x)
  have hvalue (x : Iic (-Y)) : (U x).1 = weight ν x *
      w ⟨-(x : ℝ), by change Y ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -Y from x.property)⟩ := by
    have hx : (x : ℝ) < 0 := lt_of_le_of_lt x.property (neg_neg_of_pos hYpos)
    rw [hformula, hF]
    dsimp only
    rw [neg_sq]
    field_simp [hx.ne]
    ring
  refine ⟨U, hvalue, hjets,
    PrivateWeberStateBounds.normalized_position_tendsto_one ν hYpos F U hformula, ?_⟩
  intro x
  have hx : (x : ℝ) < 0 := lt_of_le_of_lt x.property (neg_neg_of_pos hYpos)
  have hp := (model_fixedPoint_pointwise_bounds hνlo hwindow hY hcut hsmall ν w hw
    ⟨-(x : ℝ), by change Y ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -Y from x.property)⟩).2.1
  rw [hvalue]
  exact mul_pos (weight_pos ν hx) ((by norm_num : (0 : ℝ) < 2 / 3).trans_le hp)

end GiantVortex.LeftlineModelFixedPointODEBridgeV1

end
