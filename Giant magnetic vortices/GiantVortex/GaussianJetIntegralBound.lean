module

public import GiantVortex.ContinuousIntervalMixedWeightedBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weighted estimates for intrinsic jets represented by integrable value and
normalized first-derivative kernels, including kernels with a diagonal jump. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalGaussian

theorem integral_le_weight {K T c p C : ℝ} (hKT : K < T)
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hpcut : p ≤ c * K ^ 2)
    (hC : 0 ≤ C) (F : C(Icc K T, ℝ)) (x : Icc K T) (G : ℝ → ℝ)
    (hInt : IntervalIntegrable (fun s => G s * IccExtend hKT.le F s) volume K T)
    (hG : ∀ s ∈ Icc K T,
      |G s| ≤ C / (1 + min (x : ℝ) s) * Real.exp (-2 * c * |(x : ℝ) ^ 2 - s ^ 2|)) :
    |∫ s in K..T, G s * IccExtend hKT.le F s| ≤
      (4 * C / (c * K)) * sourceNorm (by linarith only [hK]) c p F *
        weight (by linarith only [hK]) c p x :=
  let ha : -1 < K := by linarith only [hK]
  let M := sourceNorm ha c p F
  have hM : 0 ≤ M := sourceNorm_nonneg ha c p F
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hforce : ∀ s ∈ Icc K T, |IccExtend hKT.le F s| ≤
      M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)) :=
    fun s hs => (congrArg abs (IccExtend_of_mem hKT.le F hs)).trans_le
      (abs_le_sourceNorm_polynomial_weight ha c p F ⟨s, hs⟩)
  have hconv := GaussianInterval.gaussian_weighted_convolution_bound
    hC hM hc hp hK hpcut x.property hInt hG hforce
  have hcoef : (4 * C * M / c) / (1 + (x : ℝ)) ≤ (4 * C / (c * K)) * M :=
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * C * M / c) hKpos
      (by linarith only [x.property.1] : K ≤ 1 + (x : ℝ))).trans_eq
      (by field_simp [hc.ne', hKpos.ne'])
  have heq : (4 * C * M / c) / (1 + (x : ℝ)) * (1 + (x : ℝ)) ^ p *
      Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)) =
      ((4 * C * M / c) / (1 + (x : ℝ))) * weight ha c p x := by
    change _ = _ * ((1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)))
    ring
  hconv.trans (heq.trans_le
    (mul_le_mul_of_nonneg_right hcoef (weight_pos ha c p x).le))

theorem jetNorm_le_of_integral_envelopes {K T c p C : ℝ} (hKT : K < T)
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hpcut : p ≤ c * K ^ 2)
    (hC : 0 ≤ C) (F : C(Icc K T, ℝ)) (z : IntervalC1.Jet K T)
    (G H : Icc K T → ℝ → ℝ)
    (hGI : ∀ x, IntervalIntegrable (fun s => G x s * IccExtend hKT.le F s) volume K T)
    (hHI : ∀ x, IntervalIntegrable (fun s => H x s * IccExtend hKT.le F s) volume K T)
    (hG : ∀ x, ∀ s ∈ Icc K T,
      |G x s| ≤ C / (1 + min (x : ℝ) s) * Real.exp (-2 * c * |(x : ℝ) ^ 2 - s ^ 2|))
    (hH : ∀ x, ∀ s ∈ Icc K T,
      |H x s| ≤ C / (1 + min (x : ℝ) s) * Real.exp (-2 * c * |(x : ℝ) ^ 2 - s ^ 2|))
    (hv : ∀ x, IntervalC1.value z x = ∫ s in K..T, G x s * IccExtend hKT.le F s)
    (hd : ∀ x, IntervalC1.velocity z x / (1 + (x : ℝ)) =
      ∫ s in K..T, H x s * IccExtend hKT.le F s) :
    jetNorm (by linarith only [hK]) c p z ≤
      (8 * C / (c * K)) * sourceNorm (by linarith only [hK]) c p F :=
  let ha : -1 < K := by linarith only [hK]
  let A := (4 * C / (c * K)) * sourceNorm ha c p F
  have hA : 0 ≤ A := mul_nonneg (by positivity) (sourceNorm_nonneg ha c p F)
  have hvalue : ∀ x, |IntervalC1.value z x| ≤ A * weight ha c p x :=
    fun x => (congrArg abs (hv x)).trans_le
      (integral_le_weight hKT hK hc hp hpcut hC F x (G x) (hGI x) (hG x))
  have hderiv : ∀ x, |IntervalC1.velocity z x| ≤ A * derivativeWeight ha c p x :=
    fun x =>
      have hb : 0 < 1 + (x : ℝ) := by linarith only [hK, x.property.1]
      have hh : |IntervalC1.velocity z x| / (1 + (x : ℝ)) ≤ A * weight ha c p x :=
        (show |IntervalC1.velocity z x| / (1 + (x : ℝ)) =
          |IntervalC1.velocity z x / (1 + (x : ℝ))| from by rw [abs_div, abs_of_pos hb]).trans_le
          ((congrArg abs (hd x)).trans_le
            (integral_le_weight hKT hK hc hp hpcut hC F x (H x) (hHI x) (hH x)))
      ((div_le_iff₀ hb).mp hh).trans_eq (by
        change (A * weight ha c p x) * (1 + (x : ℝ)) = A * ((1 + (x : ℝ)) * weight ha c p x)
        ring)
  (IntervalC1.jetNorm_le (weight ha c p) (derivativeWeight ha c p)
    (weight_pos ha c p) (derivativeWeight_pos ha c p) z hA hA hvalue hderiv).trans_eq
      (by dsimp only [A]; ring)

end GiantVortex.IntervalGaussian
end
