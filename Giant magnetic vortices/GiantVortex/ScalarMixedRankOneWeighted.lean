module

public import GiantVortex.ScalarMixedRankOneIdentity
public import GiantVortex.ScalarMixedRankOneMoments
public import GiantVortex.ContinuousIntervalMixedWeightedBound
public import GiantVortex.GaussianIntervalWeightComparison
public import GiantVortex.IntervalWeightedNormAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weighted bounds for the exact scalar endpoint rank-one correction. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedRankOneWeighted
open IntervalC1 ScalarMixedRankOneMoments

/-- The two Gaussian endpoint factors give the literal sum-norm rank-one estimate. -/
theorem rank_one_jetNorm_le {K T c p C0 C1 k σ : ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p)
    (hcut : p + 1 ≤ 6 * c * K ^ 2) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hk : |k| ≤ 2 * |σ|) (g : Jet K T)
    (hv : ∀ x : Icc K T, |value g x| ≤ C0 / (1 + (x : ℝ)) *
      Real.exp (-(2 * c) * (T ^ 2 - (x : ℝ) ^ 2)))
    (hd : ∀ x : Icc K T, |velocity g x| / (1 + (x : ℝ)) ≤ C1 / (1 + (x : ℝ)) *
      Real.exp (-(2 * c) * (T ^ 2 - (x : ℝ) ^ 2)))
    (F : C(Icc K T, ℝ)) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p
      ((k * ∫ s in K..T, IccExtend hKT.le (value g) s * IccExtend hKT.le F s) • g) ≤
      (4 * C0 * (C0 + C1) / c) * |σ| / (1 + T) ^ 2 *
        IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  let ha : -1 < K := by linarith only [hK]
  let w := IntervalGaussian.weight (b := T) ha c p
  let w1 := IntervalGaussian.derivativeWeight (b := T) ha c p
  let b : ℝ := (1 + T) * w ⟨T, hKT.le, le_rfl⟩
  let M := IntervalGaussian.sourceNorm ha c p F
  let I := ∫ s in K..T, IccExtend hKT.le (value g) s * IccExtend hKT.le F s
  have hTp : 0 < 1 + T := by linarith only [hK, hKT]
  have hwT : 0 < w ⟨T, hKT.le, le_rfl⟩ := IntervalGaussian.weight_pos ha c p _
  have hb : 0 < b := mul_pos hTp hwT
  have hM : 0 ≤ M := IntervalGaussian.sourceNorm_nonneg ha c p F
  have hvalue : ∀ x : Icc K T, |value g x| ≤ (C0 / b) * w x := by
    intro x
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hb).2
    have hh := (mul_le_mul_of_nonneg_right (hv x) hb.le).trans (target_envelope hK hc hC0 hcut x.property)
    exact hh
  have hvelocity : ∀ x : Icc K T, |velocity g x| ≤ (C1 / b) * w1 x := by
    intro x
    have hxp : 0 < 1 + (x : ℝ) := by linarith only [hK, x.property.1]
    have hh := (mul_le_mul_of_nonneg_right (hd x) hb.le).trans (target_envelope hK hc hC1 hcut x.property)
    have hn : |velocity g x| / (1 + (x : ℝ)) ≤ C1 / b * w x := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hb).2 hh
    exact ((div_le_iff₀ hxp).1 hn).trans_eq (by dsimp only [w1, IntervalGaussian.derivativeWeight, ContinuousMap.coe_mk]; ring)
  have hgnorm : IntervalGaussian.jetNorm ha c p g ≤ (C0 + C1) / b := (jetNorm_le w w1 (IntervalGaussian.weight_pos ha c p) (IntervalGaussian.derivativeWeight_pos ha c p) g (div_nonneg hC0 hb.le) (div_nonneg hC1 hb.le) hvalue hvelocity).trans_eq (by ring)
  have hint : |I| ≤ (2 * C0 * M / c) / (1 + T) * w ⟨T, hKT.le, le_rfl⟩ := forcing_moment hKT.le hK hc hp hC0 hM (fun s hs => by rw [IccExtend_of_mem hKT.le (value g) hs]; exact hv ⟨s, hs⟩) (fun s hs => by rw [IccExtend_of_mem hKT.le F hs]; exact IntervalGaussian.abs_le_sourceNorm_polynomial_weight ha c p F ⟨s, hs⟩)
  have hki : |k * I| ≤ 2 * |σ| * ((2 * C0 * M / c) / (1 + T) * w ⟨T, hKT.le, le_rfl⟩) := by
    rw [abs_mul]
    exact mul_le_mul hk hint (abs_nonneg I) (by positivity)
  have htotal := mul_le_mul hki hgnorm (IntervalC1.jetNorm_nonneg w w1 _ _ g) (show 0 ≤ 2 * |σ| * ((2 * C0 * M / c) / (1 + T) * w ⟨T, hKT.le, le_rfl⟩) by positivity)
  change IntervalGaussian.jetNorm ha c p ((k * I) • g) ≤ (4 * C0 * (C0 + C1) / c) * |σ| / (1 + T) ^ 2 * M
  change IntervalC1.jetNorm w w1 _ _ ((k * I) • g) ≤ _
  rw [jetNorm_smul]
  exact htotal.trans_eq (by dsimp only [b]; field_simp [hc.ne', hTp.ne', hwT.ne'] ; ring)

/-- Gaussian ratio and scalar first-jet bounds give the adjusted mixed-operator comparison.
The target exponent may be the source exponent or any larger exponent. -/
theorem companion_adjustment_jetNorm_le {K T c p q A B ε σ : ℝ} {d dp : ℝ → ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hcut : p + 1 ≤ 6 * c * K ^ 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ x ∈ Icc K T, 0 < d x)
    (hratio : ∀ x ∈ Icc K T, ∀ y ∈ Icc K T, x ≤ y →
      d y / d x ≤ A * Real.exp (-(2 * c) * (y ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (hε : |ε| ≤ 2 * |σ| * d T ^ 2) (dj ell : Jet K T)
    (hell : ∀ x : Icc K T, value ell x = ScalarReductionOfOrder.companion d K x)
    (hellp : ∀ x : Icc K T, velocity ell x = ScalarReductionOfOrder.companionJet d dp K x)
    (F : C(Icc K T, ℝ)) :
    let C0 := A ^ 3 / (2 * c)
    let C1 := (B * A ^ 2 / (2 * c) + 1) * A
    IntervalGaussian.jetNorm (by linarith only [hK]) c q
      (mixedIntegralOperator hKT (dj + ε • ell) ell F - mixedIntegralOperator hKT dj ell F) ≤
      (4 * C0 * (C0 + C1) / c) * |σ| / (1 + T) ^ 2 *
        IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  let C0 := A ^ 3 / (2 * c)
  let C1 := (B * A ^ 2 / (2 * c) + 1) * A
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hT := hdpos T ⟨hKT.le, le_rfl⟩
  have hk : |(-ε / d T ^ 2)| ≤ 2 * |σ| := by
    rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hT)]
    exact (div_le_iff₀ (sq_pos_of_pos hT)).2 hε
  have hv : ∀ x : Icc K T, |value (d T • ell) x| ≤ C0 / (1 + (x : ℝ)) * Real.exp (-(2 * c) * (T ^ 2 - (x : ℝ) ^ 2)) := by
    intro x
    change |d T * value ell x| ≤ _
    rw [hell x, abs_mul, abs_of_pos hT, abs_of_nonneg (ScalarReductionOfOrder.companion_nonneg x.property.1 (hdpos x x.property).le), mul_comm]
    simpa only [C0, div_mul_eq_div_div] using ScalarReductionOfOrder.companion_gaussian_bound hK (by positivity : 0 < 2 * c) hdc hdpos hratio x.property ⟨hKT.le, le_rfl⟩ x.property.2
  have hvel : ∀ x : Icc K T, |velocity (d T • ell) x| / (1 + (x : ℝ)) ≤ C1 / (1 + (x : ℝ)) * Real.exp (-(2 * c) * (T ^ 2 - (x : ℝ) ^ 2)) := by
    intro x
    change |d T * velocity ell x| / (1 + (x : ℝ)) ≤ _
    rw [hellp x, abs_mul, abs_of_pos hT, mul_comm]
    exact ScalarReductionOfOrder.companionJet_gaussian_bound hK (by positivity : 0 < 2 * c) hB hdc hdpos hratio x.property ⟨hKT.le, le_rfl⟩ x.property.2 (hjet x x.property)
  have hh := rank_one_jetNorm_le hKT hK hc hp hcut hC0 hC1 hk (d T • ell) hv hvel F
  rw [ScalarMixedRankOneIdentity.rank_one_smul] at hh
  have hid : (-ε / d T ^ 2) * d T ^ 2 = -ε := div_mul_cancel₀ (-ε) (pow_ne_zero 2 hT.ne')
  rw [hid] at hh
  rw [ScalarMixedRankOneIdentity.mixedIntegralOperator_difference]
  exact (IntervalGaussian.jetNorm_mono_exponent (by linarith only [hK]) (zero_le_one.trans hK) c hpq _).trans hh

end GiantVortex.ScalarMixedRankOneWeighted
end
