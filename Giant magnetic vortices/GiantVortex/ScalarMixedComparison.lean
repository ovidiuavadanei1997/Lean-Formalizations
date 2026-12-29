module

public import GiantVortex.ScalarMixedComparisonEndpoint
public import GiantVortex.ScalarMixedComparisonAlgebra
public import GiantVortex.ScalarMixedResolvent
public import GiantVortex.ScalarMixedResolventWeighted
public import GiantVortex.ScalarMixedConjugationBound
public import GiantVortex.ScalarMixedInverseCharacterization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite scalar comparison from actual homogeneous frames and literal inverse values. -/

noncomputable section
public section
open Set
namespace GiantVortex.ScalarMixedComparison
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus ScalarMixedComparisonAlgebra

theorem exists_comparison {K T R c B A Q p σ : ℝ} {V W d dp m mp : ℝ → ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hhalf : 2 * T ≤ R) (hR : 1 ≤ R)
    (hc : 0 < c) (hB : 0 ≤ B) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hp : 0 ≤ p) (hcut : p + 2 ≤ c * K ^ 2)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hdpos : ∀ x ∈ Icc K T, 0 < d x)
    (hdratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s / d x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2)))
    (hdjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (hm : ∀ x ∈ Icc K T, HasDerivWithinAt m (mp x) (Icc K T) x)
    (hmp : ∀ x ∈ Icc K T, HasDerivWithinAt mp (W x * m x) (Icc K T) x)
    (hmpos : ∀ x ∈ Icc K T, 0 < m x)
    (hmratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      m s / m x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2)))
    (hmjet : ∀ x ∈ Icc K T, |mp x| ≤ B * (1 + x) * m x)
    (S Sm : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (hSm : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (Sm F) x = response m (companion m K) (IccExtend hKT.le F) K T x)
    (D : C(Icc K T, ℝ)) (hD : ∀ x : Icc K T, D x = V x - W x)
    (hDbound : ∀ x : Icc K T, |D x| ≤ A / R * (1 + (x : ℝ)) ^ 3)
    (hsigma : σ = -dp T / d T - (-mp T / m T))
    (hsigmabound : |σ| ≤ Q / R * (1 + T) ^ 2)
    (hsmall : |σ * m T * companion m K T| ≤ 1 / 2) :
    let D0 := 1 / (2 * c)
    let D1 := B / (2 * c) + 1
    let H := 4 * D0 * (D0 + D1) / c
    let L := 8 * (D0 + B / (2 * c) + D1) / c
    let J := 1 / (4 * c) + B / (4 * c) + (B / (4 * c) + 1)
    let Cs := 2 * L + 32 * J / c
    let Ccmp := 1 + (8 * (J / c + 2 * J) / (c * K) +
      (L / K) * A * (L / K + H * Q) + H * Q)
    ∃ Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
        (∀ x : Icc K T, Fhalf x = (R - x) ^ (1 / 2 : ℝ) * F x) ∧
        (∀ x : Icc K T, value (Shat F) x = (R - x) ^ (-1 / 2 : ℝ) * value (S Fhalf) x)) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ c * K ^ 2 → ∀ F : C(Icc K T, ℝ),
        IntervalGaussian.jetNorm (by linarith only [hK]) c s (S F) +
          IntervalGaussian.jetNorm (by linarith only [hK]) c s (Shat F) +
          IntervalGaussian.jetNorm (by linarith only [hK]) c s (Sm F) ≤
          Cs / K * IntervalGaussian.sourceNorm (by linarith only [hK]) c s F) ∧
      (∀ F : C(Icc K T, ℝ),
        IntervalGaussian.jetNorm (by linarith only [hK]) c (p + 2) (Shat F - Sm F) ≤
          Ccmp / R * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F) := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : -1 < K := by linarith only [hK]
  have hTp : 0 < 1 + T := by linarith only [hK, hKT]
  let D0 := 1 / (2 * c)
  let D1 := B / (2 * c) + 1
  let H := 4 * D0 * (D0 + D1) / c
  let L := 8 * (D0 + B / (2 * c) + D1) / c
  let J := 1 / (4 * c) + B / (4 * c) + (B / (4 * c) + 1)
  let Cg := 8 * (J / c + 2 * J) / (c * K)
  let Cr := (L / K) * A * (L / K + H * Q)
  have hH : 0 ≤ H := by dsimp only [H, D0, D1]; positivity
  have hL : 0 ≤ L := by dsimp only [L, D0, D1]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hpcut : p ≤ c * K ^ 2 := by linarith only [hcut]
  have hrcut : p + 1 ≤ 6 * c * K ^ 2 := by nlinarith only [hcut, mul_nonneg hc.le (sq_nonneg K)]
  obtain ⟨Sa, hSaVal, hSa, hRank⟩ := ScalarMixedComparisonEndpoint.exists_adjusted_model hKT hK hc hB hm hmp hmpos hmratio hmjet hsmall Sm hSm
  let ε := -σ * m T ^ 2 / (1 + σ * m T * companion m K T)
  let r := fun x => m x + ε * companion m K x
  let rp := fun x => mp x + ε * companionJet m mp K x
  have hf := ScalarMixedEndpointControl.adjusted_frame hKT.le hm hmp hmpos hsmall
  have hslope : -rp T / r T = -dp T / d T := by
    have hh := hf.2.2.2.2.1
    change -rp T / r T = -mp T / m T + σ at hh
    rw [hsigma] at hh
    linear_combination hh
  have hdT : d T ≠ 0 := (hdpos T ⟨hKT.le, le_rfl⟩).ne'
  have hrT : r T ≠ 0 := (hf.2.2.2.2.2.1 T ⟨hKT.le, le_rfl⟩).ne'
  have hSaShared : ∀ F : C(Icc K T, ℝ), (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (Sa F) x) ∧ ∀ x : Icc K T, HasDerivWithinAt g (W x * value (Sa F) x + F x) (Icc K T) (x : ℝ)) ∧ value (Sa F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧ value (Sa F) ⟨T, hKT.le, le_rfl⟩ * dp T - velocity (Sa F) ⟨T, hKT.le, le_rfl⟩ * d T = 0 := fun F => ⟨(hSa F).1, (hSa F).2.1, (ScalarMixedResolvent.right_boundary_iff hdT hrT hslope).mp (hSa F).2.2⟩
  have hSchar := ScalarMixedInverseCharacterization.of_literal_formula hKT hd hdp hdpos S hS
  have hres : ∀ F : C(Icc K T, ℝ), S F - Sa F = S (D * value (Sa F)) := fun F => ScalarMixedResolvent.operator_difference hKT (fun x hx => (hd x hx).continuousWithinAt) (fun x hx => (hdp x hx).continuousWithinAt) hd hdp (fun x hx => (hdpos x hx).ne') S Sa (fun F => ⟨(hSchar F).2.2.1, (hSchar F).2.2.2.1, (hSchar F).2.2.2.2.1⟩) hSaShared D hD F
  have hSbase : ∀ s : ℝ, 0 ≤ s → s ≤ c * K ^ 2 → ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c s (S F) ≤ (L / K) * IntervalGaussian.sourceNorm ha c s F := fun s hs hscut F => ScalarMixedGaussianWeightedBound.of_literal_formula_strong_ratio hKT hK hc hB hs hscut hd hdp hdpos hdratio hdjet S hS F
  have hMbase : ∀ s : ℝ, 0 ≤ s → s ≤ c * K ^ 2 → ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c s (Sm F) ≤ (L / K) * IntervalGaussian.sourceNorm ha c s F := fun s hs hscut F => ScalarMixedGaussianWeightedBound.of_literal_formula_strong_ratio hKT hK hc hB hs hscut hm hmp hmpos hmratio hmjet Sm hSm F
  have hscale : H * |σ| / (1 + T) ^ 2 ≤ H * Q / R := terminal_scale_bound hH hTp hsigmabound
  have hRankQ : ∀ q : ℝ, p ≤ q → ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c q (Sa F - Sm F) ≤ (H * Q / R) * IntervalGaussian.sourceNorm ha c p F := fun q hpq F => (hRank p q hp hpq hrcut F).trans (mul_le_mul_of_nonneg_right hscale (IntervalGaussian.sourceNorm_nonneg ha c p F))
  have hbasicScale : H * Q / R ≤ H * Q := div_le_self (mul_nonneg hH hQ) hR
  have hAdj : ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c p (Sa F) ≤
      (L / K + H * Q) * IntervalGaussian.sourceNorm ha c p F := by
    intro F
    have hrank := (hRankQ p le_rfl F).trans
      (mul_le_mul_of_nonneg_right hbasicScale (IntervalGaussian.sourceNorm_nonneg ha c p F))
    exact ((jetNorm_le_sub_add ha c p (Sa F) (Sm F)).trans
      (add_le_add hrank (hMbase p hp hpcut F))).trans_eq (by ring)
  have hResNorm : ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c (p + 2) (S F - Sa F) ≤
      (Cr / R) * IntervalGaussian.sourceNorm ha c p F := by
    intro F
    have hh := ScalarMixedResolventWeighted.resolvent_jetNorm_le ha (zero_le_one.trans hK)
      (le_refl (p + 2)) (div_nonneg hL hKpos.le) (div_nonneg hA hRpos.le) S Sa D hDbound hres
      (fun G => hSbase (p + 2) (by linarith only [hp]) hcut G) hAdj F
    exact hh.trans_eq (by dsimp only [Cr]; ring)
  have hfinite : ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c (p + 2) (S F - Sm F) ≤
      ((Cr + H * Q) / R) * IntervalGaussian.sourceNorm ha c p F := by
    intro F
    exact ((jetNorm_difference_triangle ha c (p + 2) (S F) (Sa F) (Sm F)).trans
      (add_le_add (hResNorm F) (hRankQ (p + 2) (by linarith) F))).trans_eq (by ring)
  obtain ⟨Shat, hchar, hhat⟩ := ScalarMixedConjugationBound.of_literal_formula hKT hK hhalf hc hB
    hd hdp hdpos hdratio hdjet S hS
  have hsum : ∀ s : ℝ, 0 ≤ s → s ≤ c * K ^ 2 → ∀ F : C(Icc K T, ℝ),
      IntervalGaussian.jetNorm ha c s (S F) + IntervalGaussian.jetNorm ha c s (Shat F) +
        IntervalGaussian.jetNorm ha c s (Sm F) ≤
        (2 * L + 32 * J / c) / K * IntervalGaussian.sourceNorm ha c s F := by
    intro s hs hscut F
    have hh := add_le_add (add_le_add (hSbase s hs hscut F) (hhat s hs hscut F).1)
      (hMbase s hs hscut F)
    exact hh.trans_eq (by
      change (L / K * IntervalGaussian.sourceNorm ha c s F + 32 * J / (c * K) *
        IntervalGaussian.sourceNorm ha c s F) + L / K * IntervalGaussian.sourceNorm ha c s F = _
      field_simp [hc.ne', hKpos.ne']; ring)
  have hhatDiff : ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c (p + 2) (Shat F - S F) ≤
      (Cg / R) * IntervalGaussian.sourceNorm ha c p F := by
    intro F
    have hn := IntervalGaussian.sourceNorm_mono_exponent ha (zero_le_one.trans hK) c
      (show p ≤ p + 2 by linarith) F
    have hcoef : 0 ≤ 8 * (J / c + 2 * J) / (c * K * R) := by positivity
    have hh := ((hhat (p + 2) (by linarith only [hp]) hcut F).2).trans
      (mul_le_mul_of_nonneg_left hn hcoef)
    exact hh.trans_eq (by dsimp only [Cg, J]; field_simp [hc.ne', hKpos.ne', hRpos.ne'])
  have hfinal : ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c (p + 2) (Shat F - Sm F) ≤
      (1 + (Cg + Cr + H * Q)) / R * IntervalGaussian.sourceNorm ha c p F := by
    intro F
    have hh := (jetNorm_difference_triangle ha c (p + 2) (Shat F) (S F) (Sm F)).trans
      (add_le_add (hhatDiff F) (hfinite F))
    have he : Cg / R * IntervalGaussian.sourceNorm ha c p F +
        (Cr + H * Q) / R * IntervalGaussian.sourceNorm ha c p F =
        (Cg + Cr + H * Q) / R * IntervalGaussian.sourceNorm ha c p F := by ring
    exact (hh.trans_eq he).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith : Cg + Cr + H * Q ≤ 1 + (Cg + Cr + H * Q)) hRpos.le)
      (IntervalGaussian.sourceNorm_nonneg ha c p F))
  exact ⟨Shat, hchar, hsum, hfinal⟩

end GiantVortex.ScalarMixedComparison
end
