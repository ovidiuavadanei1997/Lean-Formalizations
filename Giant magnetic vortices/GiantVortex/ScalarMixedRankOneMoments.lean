module

public import GiantVortex.GaussianWeightedConvolution
public import GiantVortex.ScalarGaussianKernelBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Two endpoint factors for the exact rank-one scalar correction. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedRankOneMoments
open GaussianInterval

/-- Polynomial-Gaussian monotonicity bounds the target factor at the right endpoint. -/
theorem target_envelope {K T x c p C : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hC : 0 ≤ C)
    (hcut : p + 1 ≤ 6 * c * K ^ 2) (hx : x ∈ Icc K T) :
    (C / (1 + x) * Real.exp (-(2 * c) * (T ^ 2 - x ^ 2))) *
      ((1 + T) * ((1 + T) ^ p * Real.exp (-c * (T ^ 2 - K ^ 2)))) ≤
      C * ((1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))) := by
  have hxp : 0 < 1 + x := by linarith only [hK, hx.1]
  have hTp : 0 < 1 + T := by linarith only [hK, hx.1, hx.2]
  have hm := polynomial_gaussian_endpoint_le (c := 3 * c) (q := p + 1) (by positivity) hK (by nlinarith only [hcut]) hx.1 hx.2
  have he : Real.exp (-(2 * c) * (T ^ 2 - x ^ 2)) * Real.exp (-c * (T ^ 2 - K ^ 2)) = Real.exp (-c * (x ^ 2 - K ^ 2)) * Real.exp (-(3 * c) * (T ^ 2 - x ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hs := mul_le_mul_of_nonneg_left hm (show 0 ≤ C / (1 + x) * Real.exp (-c * (x ^ 2 - K ^ 2)) by positivity)
  rw [Real.rpow_add_one hTp.ne', Real.rpow_add_one hxp.ne'] at hs
  calc
    _ = C / (1 + x) * Real.exp (-c * (x ^ 2 - K ^ 2)) *
        ((1 + T) ^ p * (1 + T) * Real.exp (-(3 * c) * (T ^ 2 - x ^ 2))) := by
      calc
        _ = C / (1 + x) * ((1 + T) ^ p * (1 + T)) *
            (Real.exp (-(2 * c) * (T ^ 2 - x ^ 2)) * Real.exp (-c * (T ^ 2 - K ^ 2))) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ C / (1 + x) * Real.exp (-c * (x ^ 2 - K ^ 2)) * ((1 + x) ^ p * (1 + x)) := hs
    _ = _ := by field_simp [hxp.ne']

/-- Backward moment for the source factor, using the same Gaussian ratio exponent. -/
theorem forcing_moment {K T c p C M : ℝ} {g F : ℝ → ℝ}
    (hKT : K ≤ T) (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg : ∀ s ∈ Icc K T, |g s| ≤ C / (1 + s) * Real.exp (-(2 * c) * (T ^ 2 - s ^ 2)))
    (hF : ∀ s ∈ Icc K T, |F s| ≤ M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) :
    |∫ s in K..T, g s * F s| ≤
      (2 * C * M / c) / (1 + T) * ((1 + T) ^ p * Real.exp (-c * (T ^ 2 - K ^ 2))) := by
  have hT : 0 < 1 + T := by linarith only [hK, hKT]
  have hbound : ∀ s ∈ Icc K T, |g s * F s| ≤ (C * M * (1 + T) ^ p * Real.exp (-c * (T ^ 2 - K ^ 2))) * Real.exp (-c * (T ^ 2 - s ^ 2)) := by
    intro s hs
    have he := weighted_gaussian_left_envelope (K := K) (c := c) hC hM hp (hK.trans hs.1) hs.2
    rw [min_eq_right hs.2, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans (hK.trans hs.1)) hs.2 2))] at he
    rw [abs_mul]
    have hsp : 0 < 1 + s := by linarith only [hK, hs.1]
    exact (mul_le_mul (hg s hs) (hF s hs) (abs_nonneg _) (by positivity)).trans (by simpa only [neg_mul] using he)
  have hcont : Continuous (fun s => (C * M * (1 + T) ^ p * Real.exp (-c * (T ^ 2 - K ^ 2))) * Real.exp (-c * (T ^ 2 - s ^ 2))) := by fun_prop
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun s => g s * F s) hKT (Filter.Eventually.of_forall (fun s hs => by simpa only [Real.norm_eq_abs] using hbound s (Ioc_subset_Icc_self hs))) (hcont.intervalIntegrable K T)
  have hm := mul_le_mul_of_nonneg_left (backward_gaussian_moment hc hK hKT) (show 0 ≤ C * M * (1 + T) ^ p * Real.exp (-c * (T ^ 2 - K ^ 2)) by positivity)
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hb
  exact (hb.trans hm).trans_eq (by field_simp [hc.ne', hT.ne'])

end GiantVortex.ScalarMixedRankOneMoments
end
