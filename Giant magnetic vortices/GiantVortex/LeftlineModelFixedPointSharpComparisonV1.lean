module

public import GiantVortex.LeftlineModelFixedPointODEBridgeV1
public import GiantVortex.PrivateWeberStateBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sharper common model comparison bounds, derived from the actual weighted
correction and its previously proved norm estimate. This makes the existing
5/7 and 9/7 actual-D kernel API applicable on the common parameter ray. -/

public section

open Set Real
open scoped BoundedContinuousFunction

namespace GiantVortex.LeftlineModelFixedPointSharpComparisonV1

open PrivateWeberVolterra PrivateWeberVolterraFixedPoint PrivateWeberStateBounds
open LeftlineModelRowsV1 LeftlineActualModelOperatorV1
open LeftlineModelFixedPointODEBridgeV1

/-- Neither the sharp pointwise deviation nor its 5/7,9/7 consequences are
premises: the unweighted source equation produces all of them. -/
theorem model_fixedPoint_sharp_deviation {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ))
    (ν : Icc νlo νhi) (w : Ici Y →ᵇ ℝ)
    (hw : w = 1 + modelOperator hνlo hwindow hY hcut ν w) (r : Ici Y) :
    |w r - 1| ≤ 8 * |modelCoefficient ν| / (7 * (r : ℝ) ^ 2) ∧
      (5 / 7 : ℝ) ≤ w r ∧ w r ≤ (9 / 7 : ℝ) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hrpos : 0 < (r : ℝ) := hYpos.trans_le r.property
  have hνpos : 0 < (ν : ℝ) := hνlo.trans_le ν.property.1
  have hcutν : 2 * (ν : ℝ) ≤ Y ^ 2 :=
    (mul_le_mul_of_nonneg_left ν.property.2 (by norm_num)).trans hcut
  have hb : |modelCoefficient ν| / Y ^ 2 ≤ (1 / 4 : ℝ) :=
    (div_le_div_of_nonneg_right (abs_modelCoefficient_le hνlo ν.property)
      (sq_nonneg Y)).trans hsmall
  have hs : |modelCoefficient ν| / (2 * Y ^ 2) ≤ (1 / 8 : ℝ) := by
    rw [show |modelCoefficient ν| / (2 * Y ^ 2) =
      (|modelCoefficient ν| / Y ^ 2) / 2 by ring]
    linarith only [hb]
  obtain ⟨F, hF, hfixed⟩ := exists_weighted_correction_of_model_fixedPoint
    hνlo hwindow hY hcut hsmall ν w hw
  have hn := norm_fixedPoint_le_eight_sevenths hνpos hY hcutν hs F hfixed
  have heq : |w r - 1| = |F r| / (r : ℝ) ^ 2 := by
    rw [hF, abs_mul, abs_of_nonneg (sq_nonneg (r : ℝ))]
    field_simp [hrpos.ne']
  have hpoint : |w r - 1| ≤ 8 * |modelCoefficient ν| / (7 * (r : ℝ) ^ 2) := by
    rw [heq]
    calc
      |F r| / (r : ℝ) ^ 2 ≤ ‖F‖ / (r : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (F.norm_coe_le_norm r) (sq_nonneg _)
      _ ≤ (8 * |modelCoefficient ν| / 7) / (r : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hn (sq_nonneg _)
      _ = _ := by ring
  have hsquares : Y ^ 2 ≤ (r : ℝ) ^ 2 :=
    (sq_le_sq₀ hYpos.le hrpos.le).2 r.property
  have hdev : |w r - 1| ≤ (2 / 7 : ℝ) := by
    calc
      |w r - 1| ≤ 8 * |modelCoefficient ν| / (7 * (r : ℝ) ^ 2) := hpoint
      _ = (8 * |modelCoefficient ν| / 7) / (r : ℝ) ^ 2 := by ring
      _ ≤ (8 * |modelCoefficient ν| / 7) / Y ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hYpos) hsquares
      _ ≤ (2 / 7 : ℝ) := by
        rw [show (8 * |modelCoefficient ν| / 7) / Y ^ 2 =
          (8 / 7 : ℝ) * (|modelCoefficient ν| / Y ^ 2) by ring]
        linarith only [hb]
  exact ⟨hpoint, by linarith only [(abs_le.mp hdev).1],
    by linarith only [(abs_le.mp hdev).2]⟩

end GiantVortex.LeftlineModelFixedPointSharpComparisonV1

end
