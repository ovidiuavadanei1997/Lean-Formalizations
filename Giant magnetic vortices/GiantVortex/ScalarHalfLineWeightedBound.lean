module

public import GiantVortex.ScalarHalfLineGreenCalculus
public import GiantVortex.ScalarMixedKernelGaussianEstimate
public import GiantVortex.GaussianWeightedConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar half-line estimate is the limit of the manuscript's finite kernel convolution. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.ScalarHalfLine
open ScalarReductionOfOrder ScalarMixedKernelIntegral

theorem finite_response_bounds {K T c p B A : ℝ} {d dp F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hpcut : p ≤ c * K ^ 2)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (hratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s / d x ≤ Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (hFc : ContinuousOn F (Icc K T))
    (hF : ∀ s ∈ Icc K T,
      |F s| ≤ A * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) :
    let C := 1 / (2 * c) + B / (2 * c) + (B / (2 * c) + 1)
    ∀ x ∈ Icc K T,
      |ScalarMixedGreenCalculus.response d (companion d K) F K T x| ≤
        (4 * C * A / c) / (1 + x) * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)) ∧
      |ScalarMixedGreenCalculus.responseJet d dp (companion d K) (companionJet d dp K) F K T x| /
        (1 + x) ≤
        (4 * C * A / c) / (1 + x) * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)) := by
  have hdc : ContinuousOn d (Icc K T) := fun x hx => (hd x hx).continuousWithinAt
  have hec := continuousOn_companion hd (fun x hx => (hpos x hx).ne')
  have hg := ScalarMixedKernelGaussianEstimate.gaussian_envelopes hK hc zero_le_one hB
    hdc hpos (fun x hx s hs hxs => (hratio x hx s hs hxs).trans_eq (one_mul _).symm) hjet
  simp only [one_pow, mul_one, neg_mul] at hg
  refine fun x hx => ⟨?_, ?_⟩
  · simpa only [← integralResponse_eq_response hdc hec hFc hx, integralResponse] using
      GaussianInterval.gaussian_weighted_convolution_bound hg.1 hA hc hp hK hpcut hx
        (intervalIntegrable_kernel_mul (hx.1.trans hx.2) hdc hec hFc)
        (fun s hs => by simpa only [neg_mul] using hg.2.1 x hx s hs) hF
  · have hbx : 0 < 1 + x := by linarith only [hK, hx.1]
    have hint := (intervalIntegrable_jetKernel_mul (dp := dp)
      (ellp := companionJet d dp K) hdc hec hFc hx).div_const (1 + x)
    have hb := GaussianInterval.gaussian_weighted_convolution_bound hg.1 hA hc hp hK hpcut hx
      (G := fun s => jetKernel d dp (companion d K) (companionJet d dp K) x s / (1 + x))
      (by simpa only [div_mul_eq_mul_div] using hint)
      (fun s hs => by simpa only [abs_div, abs_of_pos hbx, neg_mul] using
        (hg.2.2.2.2.1 x hx s hs)) hF
    simpa only [div_mul_eq_mul_div, intervalIntegral.integral_div,
      integral_jetKernel_eq_responseJet hdc hec hFc hx, abs_div, abs_of_pos hbx] using hb

theorem response_weighted_bounds {K c p B A : ℝ} {d dp F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hpcut : p ≤ c * K ^ 2)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      d s / d x ≤ Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B * (1 + x) * d x)
    (hFc : ContinuousOn F (Ici K))
    (hi : IntegrableOn (fun s => d s * F s) (Ici K))
    (hF : ∀ s ∈ Ici K,
      |F s| ≤ A * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) :
    let C := 1 / (2 * c) + B / (2 * c) + (B / (2 * c) + 1)
    ∀ x ∈ Ici K,
      |response d (companion d K) F K x| ≤
        (4 * C / c / K) * A * ((1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))) ∧
      |responseJet d dp (companion d K) (companionJet d dp K) F K x| ≤
        (4 * C / c / K) * A * ((1 + x) * ((1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)))) := by
  intro C x hx
  have hf := fun T (hT : x ≤ T) => finite_response_bounds hK hc hp hpcut hB hA
    (fun y hy => (hd y hy.1).mono (fun _ hz => hz.1)) (fun y hy => hpos y hy.1)
    (fun y hy s _hs hys => hratio y hy.1 s hys) (fun y hy => hjet y hy.1)
    (hFc.mono (fun _ hy => hy.1)) (fun y hy => hF y hy.1) x ⟨hx, hT⟩
  have hv := le_of_tendsto (tendsto_finite_response (ell := companion d K)
    (K := K) (hi.mono_set (Ici_subset_Ici.mpr hx))).abs
    ((eventually_ge_atTop x).mono (fun T hT => (hf T hT).1))
  have hj := le_of_tendsto ((tendsto_finite_responseJet (dp := dp) (ell := companion d K)
    (ellp := companionJet d dp K) (K := K) (hi.mono_set (Ici_subset_Ici.mpr hx))).abs.div_const (1 + x))
    ((eventually_ge_atTop x).mono (fun T hT => (hf T hT).2))
  have hb : (4 * C * A / c) / (1 + x) * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)) ≤
      (4 * C / c / K) * A * ((1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))) := by
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (show 0 ≤ 4 * C * A / c by dsimp only [C]; positivity)
          (zero_lt_one.trans_le hK) (hx.trans (le_add_of_nonneg_left zero_le_one) : K ≤ 1 + x))
        (Real.rpow_nonneg (show 0 ≤ 1 + x from add_nonneg zero_le_one ((zero_le_one.trans hK).trans hx)) p)) (Real.exp_pos (-c * (x ^ 2 - K ^ 2))).le
      using 1; ring
  exact ⟨hv.trans hb, ((div_le_iff₀ (show 0 < 1 + x from
    add_pos_of_pos_of_nonneg zero_lt_one ((zero_le_one.trans hK).trans hx))).mp
    (hj.trans hb)).trans_eq (by ring)⟩

end GiantVortex.ScalarHalfLine
end
