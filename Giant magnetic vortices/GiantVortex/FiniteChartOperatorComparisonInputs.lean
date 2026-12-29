module

public import GiantVortex.ContinuousIntervalMagneticWeightedBound
public import GiantVortex.GaussianIntervalWeightComparison
public import GiantVortex.IntervalJetDerivativeIdentification

/-! Retain the common scalar bounds and identify the literal magnetic
operator before using its finite-to-limiting comparison. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft

theorem finite_chart_operator_comparison_inputs {K T R c p Cs L : ℝ}
    (hK1 : 1 ≤ K) (hKT : K < T) (hTR : T < R) (hc : 0 < c)
    (hcutq : p+2 ≤ c/2*K^2) (hRp : 0 < R) (hhalf : T ≤ R/2)
    (hCsL : Cs ≤ L) (hLm : 8/c^2+2/c ≤ L)
    (S Shat Sm M : C(Icc K T,ℝ) →ₗ[ℝ] IntervalC1.Jet K T) :
    let ha : -1 < K := by linarith only [hK1]
    let Mm := ContinuousIntervalMagneticLimit.linearMap hKT
    (∀ q : ℝ, q=p ∨ q=p+2 → ∀ F : C(Icc K T,ℝ),
      IntervalGaussian.jetNorm ha c q (S F)+IntervalGaussian.jetNorm ha c q (Shat F)+
        IntervalGaussian.jetNorm ha c q (Sm F) ≤ Cs/K*IntervalGaussian.sourceNorm ha c q F) →
    (∀ F x, IntervalC1.value (M F) x = ∫ s in (x:ℝ)..T,
      ((s-x)-(s-x)^2/(2*(R-x)))*IccExtend hKT.le F s) →
    (∀ q : ℝ, q=p ∨ q=p+2 → ∀ F : C(Icc K T,ℝ),
      IntervalGaussian.jetNorm ha c q (Shat F) ≤ L/K*IntervalGaussian.sourceNorm ha c q F ∧
      IntervalGaussian.jetNorm ha c q (Sm F) ≤ L/K*IntervalGaussian.sourceNorm ha c q F) ∧
    (∀ q : ℝ, q=p ∨ q=p+2 → ∀ F : C(Icc K T,ℝ),
      IntervalGaussian.jetNorm ha c q (Mm F) ≤ L/K*IntervalGaussian.sourceNorm ha c q F) ∧
    (∀ F : C(Icc K T,ℝ),
      IntervalGaussian.jetNorm ha c (p+2) (M F-Mm F) ≤
        (32/c^3+16/c^2)/R*IntervalGaussian.sourceNorm ha c p F) := by
  intro ha Mm hsame hM
  have hcut : p ≤ c/2*K^2 := (by linarith : p ≤ p+2).trans hcutq
  refine ⟨?_,?_,?_⟩
  · intro q hq F
    have hh := (hsame q hq F).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCsL (zero_le_one.trans hK1))
      (IntervalGaussian.sourceNorm_nonneg ha c q F))
    have h1 : 0 ≤ IntervalGaussian.jetNorm ha c q (S F) := IntervalC1.jetNorm_nonneg _ _ _ _ _
    have h2 : 0 ≤ IntervalGaussian.jetNorm ha c q (Shat F) := IntervalC1.jetNorm_nonneg _ _ _ _ _
    have h3 : 0 ≤ IntervalGaussian.jetNorm ha c q (Sm F) := IntervalC1.jetNorm_nonneg _ _ _ _ _
    exact ⟨by linarith only [hh,h1,h3],by linarith only [hh,h1,h2]⟩
  · intro q hq F
    have hqc : q ≤ c/2*K^2 := hq.elim (fun h => h.symm ▸ hcut) (fun h => h.symm ▸ hcutq)
    exact (MagneticWeighted.limit_jetNorm_le hKT hK1 hc hqc F).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLm (zero_le_one.trans hK1))
        (IntervalGaussian.sourceNorm_nonneg ha c q F))
  · intro F
    have he : M F = ContinuousIntervalGaugeResponse.linearMap hKT hTR F :=
      IntervalC1.ext_value hKT (fun x => (hM F x).trans
        (ContinuousIntervalGaugeResponse.value_linearMap hKT hTR F x).symm)
    rw [he]
    exact (IntervalGaussian.jetNorm_mono_exponent ha (zero_le_one.trans hK1) c
      (by linarith : p ≤ p+2) _).trans
      (MagneticWeighted.gauge_sub_limit_jetNorm_le hKT hTR hK1 hc hcut hRp hhalf F)

end GiantVortex.NonlinearLeft
end
