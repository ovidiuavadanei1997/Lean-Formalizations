module

public import GiantVortex.ContinuousIntervalMagneticLimit
public import GiantVortex.ContinuousIntervalMixedWeightedBound
public import GiantVortex.ScalarMagneticWeightedMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic Gaussian bounds for the literal finite and limiting magnetic operators. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.MagneticWeighted
open IntervalC1

theorem abs_integral_le_weight {K T c p C B : ℝ} (hKT : K < T) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (m : ℕ) (G : ℝ → ℝ) (F : C(Icc K T, ℝ)) (x : Icc K T)
    (hG : ∀ s ∈ Icc (x : ℝ) T, |G s| ≤ C * (s - x) ^ m)
    (hMoment : (∫ s in (x : ℝ)..T, (s - x) ^ m * (1 + s) ^ (p + 1) *
      Real.exp (-c * (s ^ 2 - (x : ℝ) ^ 2))) ≤ B * (1 + (x : ℝ)) ^ p) :
    |∫ s in (x : ℝ)..T, G s * IccExtend hKT.le F s| ≤
      C * B * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F *
        IntervalGaussian.weight (by linarith only [hK]) c p x := by
  change |∫ s in (x : ℝ)..T, G s * IccExtend hKT.le F s| ≤
    C * B * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F *
      ((1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)))
  exact (integral_le_of_gap_moment hC
    (IntervalGaussian.sourceNorm_nonneg (by linarith only [hK]) c p F)
    (hK.trans x.property.1) x.property.2 m hG
    (fun s hs => (congrArg abs (IccExtend_of_mem hKT.le F ⟨x.property.1.trans hs.1, hs.2⟩)).trans_le
      (IntervalGaussian.abs_le_sourceNorm_polynomial_weight (by linarith only [hK]) c p F
        ⟨s, ⟨x.property.1.trans hs.1, hs.2⟩⟩)) hMoment).trans_eq (by ring)

theorem abs_integral_le_derivativeWeight {K T c p C B : ℝ} (hKT : K < T) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (m : ℕ) (G : ℝ → ℝ) (F : C(Icc K T, ℝ)) (x : Icc K T)
    (hG : ∀ s ∈ Icc (x : ℝ) T, |G s| ≤ C * (s - x) ^ m)
    (hMoment : (∫ s in (x : ℝ)..T, (s - x) ^ m * (1 + s) ^ (p + 1) *
      Real.exp (-c * (s ^ 2 - (x : ℝ) ^ 2))) ≤ B * (1 + (x : ℝ)) * (1 + (x : ℝ)) ^ p) :
    |∫ s in (x : ℝ)..T, G s * IccExtend hKT.le F s| ≤
      C * B * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F *
        IntervalGaussian.derivativeWeight (by linarith only [hK]) c p x := by
  change |∫ s in (x : ℝ)..T, G s * IccExtend hKT.le F s| ≤
    C * B * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F *
      ((1 + (x : ℝ)) * ((1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2))))
  exact (integral_le_of_gap_moment hC
    (IntervalGaussian.sourceNorm_nonneg (by linarith only [hK]) c p F)
    (hK.trans x.property.1) x.property.2 m hG
    (fun s hs => (congrArg abs (IccExtend_of_mem hKT.le F ⟨x.property.1.trans hs.1, hs.2⟩)).trans_le
      (IntervalGaussian.abs_le_sourceNorm_polynomial_weight (by linarith only [hK]) c p F
        ⟨s, ⟨x.property.1.trans hs.1, hs.2⟩⟩)) hMoment).trans_eq (by ring)

/-- Separate literal kernel and moment bounds control the sum of both weighted jet norms. -/
theorem jetNorm_le_of_kernel_moments {K T c p C0 C1 B0 B1 : ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (m0 m1 : ℕ)
    (G0 G1 : ℝ → ℝ → ℝ) (F : C(Icc K T, ℝ)) (z : Jet K T)
    (hv : ∀ x : Icc K T, value z x = ∫ s in (x : ℝ)..T, G0 x s * IccExtend hKT.le F s)
    (hd : ∀ x : Icc K T, velocity z x = ∫ s in (x : ℝ)..T, G1 x s * IccExtend hKT.le F s)
    (hG0 : ∀ x : Icc K T, ∀ s ∈ Icc (x : ℝ) T, |G0 x s| ≤ C0 * (s - x) ^ m0)
    (hG1 : ∀ x : Icc K T, ∀ s ∈ Icc (x : ℝ) T, |G1 x s| ≤ C1 * (s - x) ^ m1)
    (hM0 : ∀ x : Icc K T, (∫ s in (x : ℝ)..T, (s - x) ^ m0 * (1 + s) ^ (p + 1) *
      Real.exp (-c * (s ^ 2 - (x : ℝ) ^ 2))) ≤ B0 * (1 + (x : ℝ)) ^ p)
    (hM1 : ∀ x : Icc K T, (∫ s in (x : ℝ)..T, (s - x) ^ m1 * (1 + s) ^ (p + 1) *
      Real.exp (-c * (s ^ 2 - (x : ℝ) ^ 2))) ≤ B1 * (1 + (x : ℝ)) * (1 + (x : ℝ)) ^ p) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p z ≤
      (C0 * B0 + C1 * B1) * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F :=
  (IntervalC1.jetNorm_le
    (IntervalGaussian.weight (by linarith only [hK]) c p)
    (IntervalGaussian.derivativeWeight (by linarith only [hK]) c p)
    (IntervalGaussian.weight_pos (by linarith only [hK]) c p)
    (IntervalGaussian.derivativeWeight_pos (by linarith only [hK]) c p) z
    (mul_nonneg (mul_nonneg hC0 hB0) (IntervalGaussian.sourceNorm_nonneg (by linarith only [hK]) c p F))
    (mul_nonneg (mul_nonneg hC1 hB1) (IntervalGaussian.sourceNorm_nonneg (by linarith only [hK]) c p F))
    (fun x => (congrArg abs (hv x)).trans_le
      (abs_integral_le_weight hKT hK hC0 m0 (G0 x) F x (hG0 x) (hM0 x)))
    (fun x => (congrArg abs (hd x)).trans_le
      (abs_integral_le_derivativeWeight hKT hK hC1 m1 (G1 x) F x (hG1 x) (hM1 x)))).trans_eq (by ring)

theorem velocity_gauge_eq_integral {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    velocity (ContinuousIntervalGaugeResponse.linearMap hKT hTR F) x =
      ∫ s in (x : ℝ)..T, (-(1 / 2 : ℝ) - (R - s) ^ 2 / (2 * (R - x) ^ 2)) *
        IccExtend hKT.le F s := by
  have hi : IntervalIntegrable (IccExtend hKT.le F) volume (x : ℝ) T :=
    F.continuous.Icc_extend'.intervalIntegrable x T
  have hj : IntervalIntegrable (fun s => (R - s) ^ 2 * IccExtend hKT.le F s) volume (x : ℝ) T :=
    (((continuous_const.sub continuous_id).pow 2).mul F.continuous.Icc_extend').intervalIntegrable x T
  simp_rw [sub_mul, neg_mul, div_mul_eq_mul_div, one_mul]
  rw [ContinuousIntervalGaugeResponse.velocity_linearMap,
    intervalIntegral.integral_sub
      (f := fun s => -(IccExtend hKT.le F s / 2))
      (g := fun s => (R - s) ^ 2 * IccExtend hKT.le F s / (2 * (R - x) ^ 2))
      (hi.div_const 2).neg (hj.div_const (2 * (R - x) ^ 2)),
    intervalIntegral.integral_neg, intervalIntegral.integral_div, intervalIntegral.integral_div]
  ring

/-- Uniform Gaussian bound for the finite magnetic response, with no restriction on endpoint forcing. -/
theorem gauge_jetNorm_le {K T R c p : ℝ} (hKT : K < T) (hTR : T < R)
    (hK : 1 ≤ K) (hc : 0 < c) (hp : p ≤ (c / 2) * K ^ 2) (F : C(Icc K T, ℝ)) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p
      (ContinuousIntervalGaugeResponse.linearMap hKT hTR F) ≤
      ((8 / c ^ 2 + 2 / c) / K) *
        IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  exact (jetNorm_le_of_kernel_moments (c := c) (p := p)
    (C0 := 1) (C1 := 1) (B0 := 8 / c ^ 2 / K) (B1 := 2 / c / K)
    hKT hK zero_le_one zero_le_one (by positivity) (by positivity) 1 0
    (fun x s => (s - x) - (s - x) ^ 2 / (2 * (R - x)))
    (fun x s => -(1 / 2 : ℝ) - (R - s) ^ 2 / (2 * (R - x) ^ 2))
    F (ContinuousIntervalGaugeResponse.linearMap hKT hTR F)
    (ContinuousIntervalGaugeResponse.value_linearMap hKT hTR F)
    (velocity_gauge_eq_integral hKT hTR F)
    (fun x s hs => by simpa only [one_mul, pow_one] using (gauge_kernel_abs_le
      (sub_pos.mpr (lt_of_le_of_lt x.property.2 hTR)) (sub_nonneg.mpr hs.1)
      (sub_le_sub_right (hs.2.trans hTR.le) (x : ℝ))))
    (fun x s hs => by simpa only [one_mul, pow_zero] using (gauge_velocity_kernel_abs_le
      (sub_pos.mpr (lt_of_le_of_lt x.property.2 hTR))
      (sub_nonneg.mpr (hs.2.trans hTR.le)) (sub_le_sub_left hs.1 R)))
    (fun x => by simpa only [pow_one] using gap_moment_normalized_value hc hK hp x.property.1 x.property.2)
    (fun x => by simpa only [pow_zero, one_mul] using tail_moment_normalized_velocity hc hK hp x.property.1 x.property.2)).trans_eq (by ring)

/-- The literal limiting response has the same Gaussian operator bound. -/
theorem limit_jetNorm_le {K T c p : ℝ} (hKT : K < T)
    (hK : 1 ≤ K) (hc : 0 < c) (hp : p ≤ (c / 2) * K ^ 2) (F : C(Icc K T, ℝ)) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p
      (ContinuousIntervalMagneticLimit.linearMap hKT F) ≤
      ((8 / c ^ 2 + 2 / c) / K) *
        IntervalGaussian.sourceNorm (by linarith only [hK]) c p F :=
  (jetNorm_le_of_kernel_moments (c := c) (p := p)
    (C0 := 1) (C1 := 1) (B0 := 8 / c ^ 2 / K) (B1 := 2 / c / K)
    hKT hK zero_le_one zero_le_one
    (div_nonneg (by positivity) (le_trans zero_le_one hK))
    (div_nonneg (by positivity) (le_trans zero_le_one hK)) 1 0
    (fun x s => s - x) (fun _ _ => -1)
    F (ContinuousIntervalMagneticLimit.linearMap hKT F)
    (ContinuousIntervalMagneticLimit.value_linearMap hKT F)
    (fun x => (ContinuousIntervalMagneticLimit.velocity_linearMap hKT F x).trans
      (by simp only [neg_one_mul, intervalIntegral.integral_neg]))
    (fun x s hs => by simpa only [one_mul, pow_one] using (abs_of_nonneg (sub_nonneg.mpr hs.1)).le)
    (fun _ _ _ => by simp only [abs_neg, abs_one, pow_zero, one_mul, le_refl])
    (fun x => by simpa only [pow_one] using gap_moment_normalized_value hc hK hp x.property.1 x.property.2)
    (fun x => by simpa only [pow_zero, one_mul] using tail_moment_normalized_velocity hc hK hp x.property.1 x.property.2)).trans_eq (by ring)

/-- On a window below half the radius, the finite and limiting operators differ by O(R⁻¹)
in the same Gaussian sum norm. -/
theorem gauge_sub_limit_jetNorm_le {K T R c p : ℝ} (hKT : K < T) (hTR : T < R)
    (hK : 1 ≤ K) (hc : 0 < c) (hp : p ≤ (c / 2) * K ^ 2)
    (hR : 0 < R) (hhalf : T ≤ R / 2) (F : C(Icc K T, ℝ)) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p
      (ContinuousIntervalGaugeResponse.linearMap hKT hTR F -
        ContinuousIntervalMagneticLimit.linearMap hKT F) ≤
      ((32 / c ^ 3 + 16 / c ^ 2) / R) *
        IntervalGaussian.sourceNorm (by linarith only [hK]) c p F :=
  (jetNorm_le_of_kernel_moments (c := c) (p := p)
    (C0 := 1 / R) (C1 := 2 / R) (B0 := 32 / c ^ 3) (B1 := 8 / c ^ 2)
    hKT hK (by positivity) (by positivity) (by positivity) (by positivity) 2 1
    (fun x s => -((s - x) ^ 2 / (2 * (R - x))))
    (fun x s => (s - x) / (R - x) - (s - x) ^ 2 / (2 * (R - x) ^ 2))
    F (ContinuousIntervalGaugeResponse.linearMap hKT hTR F -
      ContinuousIntervalMagneticLimit.linearMap hKT F)
    (ContinuousIntervalMagneticLimit.value_gauge_sub_limit hKT hTR F)
    (ContinuousIntervalMagneticLimit.velocity_gauge_sub_limit hKT hTR F)
    (fun x _ _ => gauge_difference_kernel_abs_le hR (by linarith only [x.property.2, hhalf]))
    (fun x s hs => by simpa only [pow_one] using (gauge_velocity_difference_kernel_abs_le hR
      (by linarith only [x.property.2, hhalf]) (sub_nonneg.mpr hs.1)
      (sub_le_sub_right (hs.2.trans hTR.le) (x : ℝ))))
    (fun x => gap_sq_moment_normalized_value hc hK hp x.property.1 x.property.2)
    (fun x => by simpa only [pow_one] using gap_moment_normalized_velocity hc hK hp x.property.1 x.property.2)).trans_eq (by ring)

end GiantVortex.MagneticWeighted
end
