module

public import GiantVortex.IntervalPairResidualAbsorption
import Mathlib.Tactic.Ring

/-! The manuscript's two residual absorptions, through the truncated model
fixed point. Both contractions use the same comparison norm. -/

public section
namespace GiantVortex.NonlinearLeft

theorem finite_limiting_comparison_of_residuals {K T c q R D H a : ℝ} (ha : -1 < K)
    (P Pt : (IntervalC1.Jet K T × IntervalC1.Jet K T) →
      (IntervalC1.Jet K T × IntervalC1.Jet K T))
    (z zt u : IntervalC1.Jet K T × IntervalC1.Jet K T)
    (hz : P z = z) (hzt : Pt zt = zt) :
    let X := IntervalGaussian.jetNorm ha c q
    let dist := fun v w : IntervalC1.Jet K T × IntervalC1.Jet K T =>
      X (v.1-w.1)+X (v.2-w.2)
    dist (P z) (P zt) ≤ (1/3:ℝ)*dist z zt →
    dist (Pt zt) (Pt u) ≤ (1/3:ℝ)*dist zt u →
    dist (P zt) (Pt zt) ≤ D/R → dist (Pt u) u ≤ H*Real.exp (-a*T^2) →
    dist z u ≤ (3/2:ℝ)*(D/R+H*Real.exp (-a*T^2)) := by
  intro X dist hLip hLipt hmap htail
  have h1 : dist z zt ≤ (3/2:ℝ)*(D/R) := by
    have hh := interval_pair_fixed_point_residual_bound ha P z zt hz hLip
    have hr : dist (P zt) zt ≤ D/R := by simpa only [hzt] using hmap
    exact hh.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  have h2 : dist zt u ≤ (3/2:ℝ)*(H*Real.exp (-a*T^2)) :=
    (interval_pair_fixed_point_residual_bound ha Pt zt u hzt hLipt).trans
      (mul_le_mul_of_nonneg_left htail (by norm_num))
  have he1 : z.1-u.1 = (z.1-zt.1)+(zt.1-u.1) := by abel
  have he2 : z.2-u.2 = (z.2-zt.2)+(zt.2-u.2) := by abel
  have hb1 : X (z.1-u.1) ≤ X (z.1-zt.1)+X (zt.1-u.1) :=
    (congrArg X he1).trans_le (IntervalC1.jetNorm_add_le _ _ _ _ _ _)
  have hb2 : X (z.2-u.2) ≤ X (z.2-zt.2)+X (zt.2-u.2) :=
    (congrArg X he2).trans_le (IntervalC1.jetNorm_add_le _ _ _ _ _ _)
  change _+_ ≤ _ at h1 h2 ⊢
  linarith only [hb1,hb2,h1,h2]

end GiantVortex.NonlinearLeft
end
