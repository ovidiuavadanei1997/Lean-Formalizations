module

public import GiantVortex.FiniteNonlinearLeftSources

/-! Uniform forcing bounds for all profiles in the original finite strong
ball. The coefficients do not depend on the endpoint or the profile. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem finite_source_ball_bounds {K T c p B r β : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2*c*K^2)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hβ : |β| ≤ 4)
    (G : C(Icc K T,ℝ)) (hG : ∀ x, |G x| ≤ B*(1+(x:ℝ)))
    (φ h : Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Y := IntervalGaussian.sourceNorm ha c p
    let W := (1+K)^p
    X φ+X h ≤ r →
      Y (scalarSourceMap β G (value φ) (value h)) ≤ (2*B*W*r+15*W^2*r^2/K)*r ∧
      Y (magneticSourceMap G (value φ) (value h)) ≤ (4*B*W*r+6*W^2*r^2/K)*r := by
  intro ha X Y W hball
  have hzero : X (0:Jet K T) = 0 := by
    simpa only [X,IntervalGaussian.jetNorm,zero_smul,abs_zero,zero_mul] using
      jetNorm_smul (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p)
        _ _ (0:ℝ) (0:Jet K T)
  have hb := finite_source_sub_bounds hK hc hcut hB hr hβ G hG φ h 0 0 hball
    (by change X 0+X 0 ≤ r; simpa only [hzero,zero_add] using hr)
  simp only [show value (0:Jet K T)=0 from rfl,scalarSourceMap_zero,magneticSourceMap_zero,
    sub_zero] at hb
  exact ⟨hb.1.trans (mul_le_mul_of_nonneg_left hball (by positivity)),
    hb.2.trans (mul_le_mul_of_nonneg_left hball (by positivity))⟩

end GiantVortex.NonlinearLeft
end
