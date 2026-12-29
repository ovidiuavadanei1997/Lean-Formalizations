module

public import GiantVortex.PrivateWeberCorrectionBounds
public import GiantVortex.PrivateWeberAuxiliaryModelJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quantitative estimates for the actual positive-ray auxiliary jet.
The two norm premises here are ordinary internal premises with fixed-point
and cutoff producers; they disappear in the final literal-nu assembly. -/

public section

open Real Set
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberAuxiliaryAsymptotics

open PrivateWeberVolterra PrivateWeberModelKernel PrivateWeberTailIntegrability
open PrivateWeberAuxiliaryModelJet PrivateWeberCorrectionBounds PrivateWeberTailFTC

theorem auxiliaryJet_relative_log_bounds {ν X : ℝ}
    (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hnorm : ‖F‖ ≤ 8 * |modelCoefficient ν| / 7)
    (hsmall : ‖F‖ / X ^ 2 ≤ (2 / 7 : ℝ))
    (r : Ici X) :
    (5 / 7 : ℝ) * weight ν (-(r : ℝ)) ≤
        (auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F r).1 ∧
    0 < (auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F r).1 ∧
    |(auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F r).1 /
      weight ν (-(r : ℝ)) - 1| ≤
        8 * |modelCoefficient ν| / (7 * (r : ℝ) ^ 2) ∧
    |(auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F r).2 /
        (auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F r).1 -
          (((ν - 1) / 2) / (r : ℝ) - (r : ℝ) / 2)| ≤
        18 * |modelCoefficient ν| / (5 * (r : ℝ) ^ 3) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hrpos : 0 < (r : ℝ) := hXpos.trans_le r.property
  have hm : 0 < weight ν (-(r : ℝ)) := weight_pos ν (neg_neg_of_pos hrpos)
  have hsq : X ^ 2 ≤ (r : ℝ) ^ 2 :=
    (sq_le_sq₀ hXpos.le hrpos.le).2 r.property
  have hCorrNorm : |correction X F (r : ℝ)| ≤ ‖F‖ / (r : ℝ) ^ 2 := by
    rw [correction, extendRight_apply_of_le X F (r : ℝ) r.property,
      abs_div, abs_sq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm r
  have hCorrSmall : |correction X F (r : ℝ)| ≤ (2 / 7 : ℝ) := by
    calc
      _ ≤ ‖F‖ / (r : ℝ) ^ 2 := hCorrNorm
      _ ≤ ‖F‖ / X ^ 2 :=
        div_le_div_of_nonneg_left (norm_nonneg F) (sq_pos_of_pos hXpos) hsq
      _ ≤ _ := hsmall
  have hden : (5 / 7 : ℝ) ≤ 1 + correction X F (r : ℝ) := by
    have hn := neg_le_abs (correction X F (r : ℝ))
    linarith only [hn, hCorrSmall]
  have hdenpos : 0 < 1 + correction X F (r : ℝ) :=
    (by norm_num : (0 : ℝ) < 5 / 7).trans_le hden
  have hrelative :
      (auxiliaryJet ν hXpos F r).1 / weight ν (-(r : ℝ)) - 1 =
        correction X F (r : ℝ) := by
    change weight ν (-(r : ℝ)) * (1 + correction X F (r : ℝ)) /
      weight ν (-(r : ℝ)) - 1 = _
    field_simp [hm.ne']; ring
  have hlog : (auxiliaryJet ν hXpos F r).2 /
      (auxiliaryJet ν hXpos F r).1 -
        (((ν - 1) / 2) / (r : ℝ) - (r : ℝ) / 2) =
      correctionSlope ν X F (r : ℝ) / (1 + correction X F (r : ℝ)) := by
    dsimp only [auxiliaryJet]
    field_simp [hm.ne', hdenpos.ne']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (5 / 7 : ℝ) * weight ν (-(r : ℝ)) ≤
      weight ν (-(r : ℝ)) * (1 + correction X F (r : ℝ))
    calc
      _ = weight ν (-(r : ℝ)) * (5 / 7 : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hden hm.le
  · change 0 < weight ν (-(r : ℝ)) * (1 + correction X F (r : ℝ))
    exact mul_pos hm hdenpos
  · rw [hrelative]
    calc
      _ ≤ ‖F‖ / (r : ℝ) ^ 2 := hCorrNorm
      _ ≤ (8 * |modelCoefficient ν| / 7) / (r : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnorm (sq_nonneg _)
      _ = _ := by ring
  · rw [hlog, abs_div, abs_of_pos hdenpos]
    have hSlope := correctionSlope_abs_le hXpos F hsmall r.property (hcut.trans hsq)
    calc
      _ ≤ |correctionSlope ν X F (r : ℝ)| / (5 / 7 : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
      _ ≤ (18 * |modelCoefficient ν| / (7 * (r : ℝ) ^ 3)) / (5 / 7 : ℝ) :=
        div_le_div_of_nonneg_right hSlope (by norm_num)
      _ = _ := by ring

end GiantVortex.PrivateWeberAuxiliaryAsymptotics

end
