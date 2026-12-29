module

public import GiantVortex.PrivateWeberGaussianTailMoment
public import GiantVortex.PrivateWeberTailFTC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual absolute tailB and correction-slope bounds. The ordinary BCF
norm premise is supplied by the genuine fixed-point norm producer in the
final assembly; no Gaussian moment or derivative estimate is assumed. -/

public section

open Real Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberCorrectionBounds

open PrivateWeberVolterra PrivateWeberModelKernel PrivateWeberTailIntegrability
open PrivateWeberTailFTC PrivateWeberGaussianTailMoment PrivateWeberKernelContinuity

theorem tailFactor_abs_le {X s : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) (hsmall : ‖F‖ / X ^ 2 ≤ (2 / 7 : ℝ)) (hs : X ≤ s) :
    |tailFactor X F s| ≤ (9 / 7 : ℝ) / s ^ 2 := by
  have hspos : 0 < s := hX.trans_le hs
  have hsq : X ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hX.le hspos.le).2 hs
  have hcorr : |extendRight X F s / s ^ 2| ≤ (2 / 7 : ℝ) := by
    calc
      _ ≤ ‖F‖ / s ^ 2 := by
        rw [abs_div, abs_sq]
        exact div_le_div_of_nonneg_right (extendRight_abs_le X F s) (sq_nonneg s)
      _ ≤ ‖F‖ / X ^ 2 :=
        div_le_div_of_nonneg_left (norm_nonneg F) (sq_pos_of_pos hX) hsq
      _ ≤ _ := hsmall
  have hnum : |1 + extendRight X F s / s ^ 2| ≤ (9 / 7 : ℝ) := by
    have hadd := abs_add_le (1 : ℝ) (extendRight X F s / s ^ 2)
    rw [abs_one] at hadd
    linarith only [hadd, hcorr]
  rw [tailFactor, abs_div, abs_sq]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg s)

theorem tailB_abs_le {ν X x : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) (hsmall : ‖F‖ / X ^ 2 ≤ (2 / 7 : ℝ))
    (hx : X ≤ x) (hcut : 2 * ν ≤ x ^ 2) :
    |tailB ν X F x| ≤ (18 / 7 : ℝ) * weight ν (-x) ^ 2 / x ^ 3 := by
  have hxpos : 0 < x := hX.trans_le hx
  obtain ⟨hint, hmoment⟩ := model_gaussian_inverse_square_tail hxpos hcut
  have hbound : ∀ᵐ s ∂volume.restrict (Ici x),
      ‖bIntegrand ν X F s‖ ≤ (9 / 7 : ℝ) * (weight ν (-s) ^ 2 / s ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs, bIntegrand, abs_mul, abs_sq]
    calc
      _ ≤ weight ν (-s) ^ 2 * ((9 / 7 : ℝ) / s ^ 2) :=
        mul_le_mul_of_nonneg_left (tailFactor_abs_le hX F hsmall (hx.trans hs))
          (sq_nonneg _)
      _ = _ := by ring
  have hi := norm_integral_le_of_norm_le (hint.const_mul (9 / 7 : ℝ)) hbound
  rw [integral_const_mul, Real.norm_eq_abs] at hi
  change |tailB ν X F x| ≤ _ at hi
  calc
    _ ≤ (9 / 7 : ℝ) * ∫ s in Ici x, weight ν (-s) ^ 2 / s ^ 2 := hi
    _ ≤ (9 / 7 : ℝ) * (2 * weight ν (-x) ^ 2 / x ^ 3) :=
      mul_le_mul_of_nonneg_left hmoment (by norm_num)
    _ = _ := by ring

theorem correctionSlope_abs_le {ν X x : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) (hsmall : ‖F‖ / X ^ 2 ≤ (2 / 7 : ℝ))
    (hx : X ≤ x) (hcut : 2 * ν ≤ x ^ 2) :
    |correctionSlope ν X F x| ≤ 18 * |modelCoefficient ν| / (7 * x ^ 3) := by
  have hxpos : 0 < x := hX.trans_le hx
  have hw : 0 < weight ν (-x) := weight_pos ν (neg_neg_of_pos hxpos)
  have hρ : 0 < positiveDensity ν x := by
    change 0 < (weight ν (-x) ^ 2)⁻¹
    exact inv_pos.mpr (sq_pos_of_pos hw)
  rw [correctionSlope, abs_mul, abs_mul, abs_of_pos hρ]
  calc
    _ ≤ |modelCoefficient ν| * positiveDensity ν x *
        ((18 / 7 : ℝ) * weight ν (-x) ^ 2 / x ^ 3) :=
      mul_le_mul_of_nonneg_left (tailB_abs_le hX F hsmall hx hcut)
        (mul_nonneg (abs_nonneg _) hρ.le)
    _ = _ := by
      dsimp only [positiveDensity, inverseSquare]
      field_simp [hw.ne', hxpos.ne']

end GiantVortex.PrivateWeberCorrectionBounds

end
