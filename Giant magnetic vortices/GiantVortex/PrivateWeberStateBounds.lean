module

public import GiantVortex.PrivateWeberVolterraFixedPoint
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Produced correction limits and position bounds. Any displayed formula
premise is the first component of the actual reflected auxiliary state. -/

public section

open Set Real Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateWeberStateBounds

open PrivateWeberVolterra PrivateWeberVolterraFixedPoint PrivateWeberModelKernel

/-- The genuine fixed-point norm estimate sharpens at the literal cutoff.
The smallness premise is supplied by the ordinary cutoff estimates. -/
theorem norm_fixedPoint_le_eight_sevenths {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (hsmall : |modelCoefficient ν| / (2 * X ^ 2) ≤ (1 / 8 : ℝ))
    (F : Ici X →ᵇ ℝ) (hF : F = affineVolterra hν hX hcut F) :
    ‖F‖ ≤ 8 * |modelCoefficient ν| / 7 := by
  have hlt : |modelCoefficient ν| / (2 * X ^ 2) < 1 :=
    hsmall.trans_lt (by norm_num)
  apply (norm_le_of_affineVolterra_fixedPoint hν hX hcut hlt F hF).trans
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
  have hp := mul_le_mul_of_nonneg_left hsmall (abs_nonneg (modelCoefficient ν))
  nlinarith only [hp]

/-- Every supplied bounded correction has coefficient zero at the exact
closed-ray minus-infinity filter; no jet or normalization is assumed. -/
theorem correction_tendsto_zero (X : ℝ) (F : Ici X →ᵇ ℝ) :
    Tendsto
      (fun x : Iic (-X) =>
        F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2)
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (0 : ℝ)) := by
  have hval : Tendsto (fun x : Iic (-X) => (x : ℝ))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) atBot := tendsto_comap
  have hneg := tendsto_neg_atBot_atTop.comp hval
  have hsq : Tendsto (fun x : Iic (-X) => (x : ℝ) ^ 2)
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) atTop := by
    simpa only [Function.comp_def, neg_sq] using
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hneg
  apply squeeze_zero_norm (a := fun x : Iic (-X) => ‖F‖ / (x : ℝ) ^ 2)
  · intro x
    simpa only [norm_div, Real.norm_eq_abs, abs_sq] using
      div_le_div_of_nonneg_right
        (F.norm_coe_le_norm ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩)
        (sq_nonneg (x : ℝ))
  · exact tendsto_const_nhds.div_atTop hsq

/-- The first component formula produced by reflection gives coefficient-one
normalization. Its sole formula premise has a concrete auxiliary-jet producer. -/
theorem normalized_position_tendsto_one (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) (U : ContinuousMap (Iic (-X)) (ℝ × ℝ))
    (hformula : ∀ x : Iic (-X), (U x).1 = weight ν (x : ℝ) *
      (1 + F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2)) :
    Tendsto (fun x : Iic (-X) => (U x).1 / weight ν (x : ℝ))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
  have heq : (fun x : Iic (-X) => (U x).1 / weight ν (x : ℝ)) =
      (fun x : Iic (-X) =>
        1 + F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2) := by
    funext x
    have hxle : (x : ℝ) ≤ -X := x.property
    have hx : (x : ℝ) < 0 := by linarith only [hxle, hX]
    rw [hformula x]
    field_simp [(weight_pos ν hx).ne']
  rw [heq]
  simpa only [add_zero] using tendsto_const_nhds.add (correction_tendsto_zero X F)

/-- A produced normalized correction bound gives positivity on the entire
closed ray, not just eventually. -/
theorem position_lower_bound_of_small_norm (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) (U : ContinuousMap (Iic (-X)) (ℝ × ℝ))
    (hformula : ∀ x : Iic (-X), (U x).1 = weight ν (x : ℝ) *
      (1 + F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2))
    (hsmall : ‖F‖ / X ^ 2 ≤ (2 / 7 : ℝ)) :
    ∀ x : Iic (-X),
      (5 / 7 : ℝ) * weight ν (x : ℝ) ≤ (U x).1 ∧ 0 < (U x).1 := by
  intro x
  have hxle : (x : ℝ) ≤ -X := x.property
  have hx : (x : ℝ) < 0 := by linarith only [hxle, hX]
  have hXneg : X ≤ -(x : ℝ) := by linarith only [hxle]
  have hsq : X ^ 2 ≤ (x : ℝ) ^ 2 := by
    simpa only [neg_sq] using
      (sq_le_sq₀ hX.le (neg_nonneg.mpr hx.le)).mpr hXneg
  have hbound :
      |F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2| ≤ (2 / 7 : ℝ) := by
    calc
      _ ≤ ‖F‖ / (x : ℝ) ^ 2 := by
        simpa only [Real.norm_eq_abs, abs_div, abs_sq] using
          div_le_div_of_nonneg_right
            (F.norm_coe_le_norm ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩)
            (sq_nonneg (x : ℝ))
      _ ≤ ‖F‖ / X ^ 2 :=
        div_le_div_of_nonneg_left (norm_nonneg F) (sq_pos_of_pos hX) hsq
      _ ≤ (2 / 7 : ℝ) := hsmall
  have hlower : (5 / 7 : ℝ) ≤
      1 + F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2 := by
    have hn := neg_le_abs
      (F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2)
    linarith only [hn, hbound]
  have hw := weight_pos ν hx
  constructor
  · rw [hformula x]
    calc
      (5 / 7 : ℝ) * weight ν (x : ℝ) = weight ν (x : ℝ) * (5 / 7 : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower hw.le
  · rw [hformula x]
    exact mul_pos hw ((by norm_num : (0 : ℝ) < 5 / 7).trans_le hlower)

/-- On the actual negative carrier the existing literal weight is precisely
the denominator printed in the public goal. -/
theorem weight_eq_goal_normalizer (ν : ℝ) {x : ℝ} (hx : x < 0) :
    weight ν x = Real.rpow |x| ((ν - 1) / 2) * Real.exp (-(x ^ 2) / 4) := by
  rw [abs_of_neg hx]
  rfl

end GiantVortex.PrivateWeberStateBounds

end
