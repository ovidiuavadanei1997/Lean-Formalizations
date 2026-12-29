module

public import GiantVortex.FiniteIntegralFixedPoint
public import GiantVortex.NonlinearLeftBallBounds

/-! Invariance of the original interval ball from the homogeneous bound and
its already proved nonlinear contraction, evaluated against zero. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem finite_ball_of_small_homogeneous {K T c p C r β : ℝ}
    (ha : -1 < K) (hr : 0 ≤ r) (G : C(Icc K T,ℝ))
    (v : IntervalC1.Jet K T) (S M : C(Icc K T,ℝ) →ₗ[ℝ] IntervalC1.Jet K T) :
    let X := IntervalGaussian.jetNorm ha c p
    X (C • v) ≤ r/3 →
    (∀ v φ h ψ k : IntervalC1.Jet K T, X φ+X h ≤ r → X ψ+X k ≤ r →
      X ((v+S (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h)))-
        (v+S (scalarSourceMap β G (IntervalC1.value ψ) (IntervalC1.value k))))+
      X (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))-
        M (magneticSourceMap G (IntervalC1.value ψ) (IntervalC1.value k))) ≤
        (1/3:ℝ)*(X (φ-ψ)+X (h-k))) →
    ∀ φ h : IntervalC1.Jet K T, X φ+X h ≤ r →
      X (C • v+S (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h)))+
        X (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))) ≤ r := by
  intro X hv hLip φ h hball
  have hzero : X 0 = 0 := interval_jetNorm_zero _ _ _ _
  have hresponse := hLip 0 φ h 0 0 hball
    (show X 0+X 0 ≤ r by simpa only [hzero, zero_add] using hr)
  simp only [show IntervalC1.value (0:IntervalC1.Jet K T)=0 from rfl,
    scalarSourceMap_zero, magneticSourceMap_zero, map_zero, zero_add, sub_zero] at hresponse
  exact sum_ball_bound X (IntervalC1.jetNorm_add_le _ _ _ _) hr hv
    (hresponse.trans ((mul_le_mul_of_nonneg_left hball (by norm_num)).trans_eq (by ring)))

end GiantVortex.NonlinearLeft
end
