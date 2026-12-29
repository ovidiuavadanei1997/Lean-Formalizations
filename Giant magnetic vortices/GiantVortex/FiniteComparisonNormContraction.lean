module

public import GiantVortex.FiniteNonlinearLeftContraction
public import GiantVortex.GaussianIntervalNormScaling
public import GiantVortex.NonlinearLeftRadius

/-! The comparison-norm contraction on the original invariant ball.
The nonlinear estimate is rerun at q; scaling the old contraction would not suffice. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem finite_comparison_contraction {K T c p q B ε β L : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hpq : p ≤ q) (hcut : q ≤ 2*c*K^2)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hβ : |β| ≤ 4) (hL : 0 ≤ L)
    (hlarge : 3*(6*L*B*ε+21*L*ε^2) ≤ K)
    (G : C(Icc K T, ℝ)) (hG : ∀ x, |G x| ≤ B*(1+(x:ℝ)))
    (S M : C(Icc K T, ℝ) →ₗ[ℝ] IntervalC1.Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Xq := IntervalGaussian.jetNorm ha c q
    let Yq := IntervalGaussian.sourceNorm ha c q
    (∀ F, Xq (S F) ≤ L/K*Yq F) → (∀ F, Xq (M F) ≤ L/K*Yq F) →
    ∀ v φ h ψ k : IntervalC1.Jet K T,
    X φ+X h ≤ ε*(1+K)^(-p) → X ψ+X k ≤ ε*(1+K)^(-p) →
    Xq ((v+S (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h)))-
      (v+S (scalarSourceMap β G (IntervalC1.value ψ) (IntervalC1.value k)))) +
    Xq (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))-
      M (magneticSourceMap G (IntervalC1.value ψ) (IntervalC1.value k))) ≤
      (1/3 : ℝ)*(Xq (φ-ψ)+Xq (h-k)) := by
  intro ha X Xq Yq hS hM v φ h ψ k hball hball'
  have hsmall : 6*L*B*(1+K)^q*(ε*(1+K)^(-q))/K+
      21*L*((1+K)^q)^2*(ε*(1+K)^(-q))^2/K^2 ≤ 1/3 :=
    (radius_coefficient hK).trans_le (contraction_coefficient_le_third hK hL hlarge)
  exact (finite_map_sub_bound hK hc hcut hB (mul_nonneg hε (by positivity)) hβ hL
    G hG S M v φ h ψ k hS hM
    (IntervalGaussian.pair_ball_mono_exponent ha c hpq φ h hball)
    (IntervalGaussian.pair_ball_mono_exponent ha c hpq ψ k hball')).trans
      (mul_le_mul_of_nonneg_right hsmall (add_nonneg
        (IntervalC1.jetNorm_nonneg _ _ _ _ _) (IntervalC1.jetNorm_nonneg _ _ _ _ _)))

end GiantVortex.NonlinearLeft
end
