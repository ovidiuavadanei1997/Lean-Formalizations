module

public import GiantVortex.TruncatedGaussianHomogeneous
public import GiantVortex.FiniteNonlinearBallInvariance
public import GiantVortex.FiniteComparisonNormContraction

/-! Fixed points of the truncated limiting map on the original strong ball.
Only the forcing is truncated; the homogeneous mode is the physical restriction. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem existsUnique_truncated_fixedPoint_of_bounds {K T c p B BG L ε β Cph : ℝ}
    {d dp : ℝ → ℝ} (hK : 1 ≤ K) (hKT : K < T) (hc : 0 < c) (hp : 0 ≤ p)
    (hcut : p ≤ 2*c*K^2) (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hε : 0 ≤ ε)
    (hβ : |β| ≤ 4) (hL : 0 ≤ L) (hlarge : 3*(6*L*BG*ε+21*L*ε^2) ≤ K)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ContinuousOn dp (Ici K))
    (hbound : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*|d x|)
    (hphase : ∀ C : ℝ, |C-Cph| ≤ Cph/2 → |C| *(4+2*B) ≤ ε/3)
    (G : C(Icc K T,ℝ)) (hG : ∀ x, |G x| ≤ BG*(1+(x:ℝ)))
    (S M : C(Icc K T,ℝ) →ₗ[ℝ] IntervalC1.Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Y := IntervalGaussian.sourceNorm ha c p
    (∀ F, X (S F) ≤ L/K*Y F) → (∀ F, X (M F) ≤ L/K*Y F) →
    ∃ v : IntervalC1.Jet K T,
      (∀ x : Icc K T, IntervalC1.value v x = d x ∧ IntervalC1.velocity v x = dp x) ∧
      ∀ C : ℝ, |C-Cph| ≤ Cph/2 →
      (∀ φ h : IntervalC1.Jet K T, X φ+X h ≤ ε*(1+K)^(-p) →
        X (C • v+S (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h)))+
          X (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))) ≤ ε*(1+K)^(-p)) ∧
      ∃! z : IntervalC1.Jet K T × IntervalC1.Jet K T,
        X z.1+X z.2 ≤ ε*(1+K)^(-p) ∧
        z.1 = C • v+S (scalarSourceMap β G (IntervalC1.value z.1) (IntervalC1.value z.2)) ∧
        z.2 = M (magneticSourceMap G (IntervalC1.value z.1) (IntervalC1.value z.2)) := by
  intro ha X Y hS hM
  obtain ⟨v,hv,hn⟩ := exists_truncated_homogeneous (T := T) hK hp hB hd hdp hbound hjet
  have hLip := finite_comparison_contraction (p := p) (q := p) hK hc le_rfl hcut
    hBG hε hβ hL hlarge G hG S M hS hM
  refine ⟨v,hv,fun C hC => ?_⟩
  have hvC : X (C • v) ≤ (ε*(1+K)^(-p))/3 := calc
    X (C • v) = |C| * X v := IntervalC1.jetNorm_smul _ _ _ _ C v
    _ ≤ |C| * ((4+2*B)*(1+K)^(-p)) := mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity))) (abs_nonneg C)
    _ = (|C| * (4+2*B))*(1+K)^(-p) := by ring
    _ ≤ (ε/3)*(1+K)^(-p) := mul_le_mul_of_nonneg_right (hphase C hC) (by positivity)
    _ = _ := by ring
  have hball := finite_ball_of_small_homogeneous ha (mul_nonneg hε (by positivity))
    G v S M hvC hLip
  exact ⟨hball, existsUnique_finite_integral_fixedPoint hKT ha (mul_nonneg hε (by positivity))
    G v S M hball (hLip (C • v))⟩

end GiantVortex.NonlinearLeft
end
