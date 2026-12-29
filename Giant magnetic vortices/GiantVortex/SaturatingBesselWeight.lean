module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import GiantVortex.CoreWKBSquareRootJets
import GiantVortex.RadialKernelEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary bounds for the saturating comparison weight on the exterior ray. -/

public section
namespace GiantVortex

/-- The saturating weight absorbs one inverse radial factor. -/
theorem saturating_weight_reciprocal (K R y : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hy : K ≤ y) :
    1 / (R + y) ≤ min ((1 + y - K) / (R + K)) 1 := by
  have hp : 0 < R + K := by linarith only [hR, hK]
  have hpy : 0 < R + y := by linarith only [hR, hK, hy]
  refine le_min ?_ ((div_le_one hpy).mpr (by linarith only [hR, hK, hy]))
  calc
    _ ≤ 1 / (R + K) := one_div_le_one_div_of_le hp (by linarith only [hy])
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hy]) hp.le

/-- The relative radial displacement is controlled before and after saturation. -/
theorem saturating_weight_fraction (K R y : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hy : K ≤ y) :
    y / (R + y) ≤ K * min ((1 + y - K) / (R + K)) 1 := by
  have hp : 0 < R + K := by linarith only [hR, hK]
  rcases le_total ((1 + y - K) / (R + K)) 1 with h | h
  · rw [min_eq_left h, ← mul_div_assoc]
    calc
      _ ≤ y / (R + K) := div_le_div_of_nonneg_left (by linarith only [hy, hK]) hp
        (by linarith only [hy])
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hp.le
        nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hy)]
  · rw [min_eq_right h, mul_one]
    have hpy : 0 < R + y := by linarith only [hR, hK, hy]
    exact ((div_le_one hpy).mpr (by linarith only [hR])).trans hK

/-- The radial prefactor differs from one by at most the relative displacement. -/
theorem saturating_weight_sqrt (K R y : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hy : K ≤ y) :
    |Real.sqrt (R / (R + y)) - 1| ≤ K * min ((1 + y - K) / (R + K)) 1 := by
  have hp : 0 < R + y := by linarith only [hR, hK, hy]
  have hx : R / (R + y) ≤ 1 := (div_le_one hp).mpr (by linarith only [hK, hy])
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_one.mpr hx)), neg_sub]
  calc
    _ ≤ 1 - R / (R + y) := sub_le_sub_left (Real.le_sqrt_self_iff.mpr hx) _
    _ = y / (R + y) := by rw [one_sub_div hp.ne', add_sub_cancel_left]
    _ ≤ _ := saturating_weight_fraction K R y hK hR hy

/-- The value error, first derivative and inverse radius share a single weight. -/
theorem saturating_weight_profile (K R y : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hy : K ≤ y) :
    |Real.sqrt (R / (R + y)) - 1| + |deriv (fun t : ℝ => Real.sqrt (R / (R + t))) y| +
        1 / (R + y) ≤ (K + 2) * min ((1 + y - K) / (R + K)) 1 := by
  have hp : 0 < R + y := by linarith only [hR, hK, hy]
  have hx : R / (R + y) ≤ 1 := (div_le_one hp).mpr (by linarith only [hK, hy])
  have hd : HasDerivAt (fun t : ℝ => Real.sqrt (R / (R + t)))
      (-(Real.sqrt (R / (R + y)) / (2 * (R + y)))) y := by
    have h := CoreWKB.radius_prefactor_hasDerivAt (zero_lt_one.trans_le hR)
      (show -y < R by linarith only [hp])
    simpa only [Function.comp_def, Pi.neg_apply, sub_neg_eq_add, mul_neg_one]
      using h.comp y (hasDerivAt_id' y).neg
  have hderiv : |deriv (fun t : ℝ => Real.sqrt (R / (R + t))) y| ≤ 1 / (R + y) := by
    rw [hd.deriv, abs_neg, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (mul_pos zero_lt_two hp).le), ← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [Real.sqrt_le_one.mpr hx]) hp.le
  linarith only [saturating_weight_sqrt K R y hK hR hy, hderiv,
    saturating_weight_reciprocal K R y hK hR hy]

/-- Transport along a Volterra integration interval costs at most one affine factor. -/
theorem saturating_weight_transport (K R y s : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hy : K ≤ y) (hs : y ≤ s) :
    min ((1 + s - K) / (R + K)) 1 ≤ (1 + s - y) * min ((1 + y - K) / (R + K)) 1 := by
  rcases le_total ((1 + y - K) / (R + K)) 1 with h | h
  · rw [min_eq_left h, ← mul_div_assoc]
    refine (min_le_left _ _).trans (div_le_div_of_nonneg_right ?_ (by linarith only [hR, hK]))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hy)]
  · rw [min_eq_right h, mul_one]
    exact (min_le_right _ _).trans (by linarith only [hs])

/-- Control both the deviation of the kernel's radial prefactor and its two
inverse-radius errors by the weight at the integration point. -/
theorem saturating_weight_kernel_ratio (K R y s : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hy : K ≤ y) (hs : y ≤ s) :
    |Real.sqrt ((R + s) / (R + y)) - 1| +
        Real.sqrt ((R + s) / (R + y)) * (1 / (R + y) + 1 / (R + s)) ≤
      4 * (1 + s - y) ^ 2 * min ((1 + s - K) / (R + K)) 1 := by
  have hu : 1 ≤ R + y := by linarith only [hK, hR, hy]
  have hu0 := zero_lt_one.trans_le hu
  have huv : R + y ≤ R + s := by linarith only [hs]
  have hx := (one_le_div hu0).mpr huv
  have hD : 1 ≤ 1 + s - y := by linarith only [hs]
  have hroot : Real.sqrt ((R + s) / (R + y)) ≤ 1 + s - y := by
    refine (RadialKernelEnvelope.sqrt_ratio_le_affine hu huv).trans ?_
    exact le_of_eq (by ring)
  have hdiff : |Real.sqrt ((R + s) / (R + y)) - 1| ≤ (1 + s - y) * (1 / (R + y)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr hx)), ← mul_div_assoc, mul_one]
    refine (sub_le_sub (Real.sqrt_le_self_iff.mpr (Or.inr hx)) (le_refl (1 : ℝ))).trans ?_
    rw [div_sub_one hu0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hu0.le
  have hinv := one_div_le_one_div_of_le hu0 huv
  have hw : 1 / (R + y) ≤ min ((1 + s - K) / (R + K)) 1 := by
    refine (saturating_weight_reciprocal K R y hK hR hy).trans (min_le_min ?_ le_rfl)
    exact div_le_div_of_nonneg_right (by linarith only [hs]) (by linarith only [hK, hR])
  calc
    _ ≤ (1 + s - y) * (1 / (R + y)) +
        (1 + s - y) * (1 / (R + y) + 1 / (R + y)) := by
      exact add_le_add hdiff (mul_le_mul hroot (add_le_add le_rfl hinv)
        (add_nonneg (one_div_pos.mpr hu0).le (one_div_pos.mpr (hu0.trans_le huv)).le)
        (zero_le_one.trans hD))
    _ = (3 * (1 + s - y)) * (1 / (R + y)) := by ring
    _ ≤ _ := by
      apply mul_le_mul _ hw (one_div_pos.mpr hu0).le (mul_nonneg (by norm_num) (sq_nonneg _))
      nlinarith only [hD, sq_nonneg (1 + s - y - 1)]

end GiantVortex
end
