module

public import GiantVortex.FiniteNonlinearMapComparison
public import GiantVortex.FiniteLimitingResidualComparison
public import GiantVortex.FiniteComparisonNormContraction
public import GiantVortex.GaussianLogWindowTail

/-! The two contractions on the original strong ball combine the finite-map
residual and the omitted nonlinear tail, with constants independent of the
coupling, amplitude, radius and profiles. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem nonlinear_two_map_comparison {K T c p ε β R A L Ds Dm Dv Mamp C H : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p+2 ≤ 2*c*K^2)
    (hε : 0 ≤ ε) (hβ : |β| ≤ 4) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hDs : 0 ≤ Ds) (hDm : 0 ≤ Dm)
    (hDv : 0 ≤ Dv) (hC : |C| ≤ Mamp) (hH : 0 ≤ H)
    (hlarge : 3*(6*L*6*ε+21*L*ε^2) ≤ K)
    (htailrate : Real.exp (-(c/4)*T^2) ≤ 1/R^2)
    (G Gm : C(Icc K T,ℝ))
    (hG : ∀ x, |G x| ≤ 6*(1+(x:ℝ))) (hGm : ∀ x, |Gm x| ≤ 6*(1+(x:ℝ)))
    (hdef : ∀ x, |G x-Gm x| ≤ A/R*(1+(x:ℝ))^2)
    (S Sm M Mm : C(Icc K T,ℝ) →ₗ[ℝ] Jet K T)
    (v vm : Jet K T) (z zt u : Jet K T × Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Xq := IntervalGaussian.jetNorm ha c (p+2)
    let Y := IntervalGaussian.sourceNorm ha c p
    let Yq := IntervalGaussian.sourceNorm ha c (p+2)
    let r := ε*(1+K)^(-p)
    let W := (1+K)^p
    let Hs := (12*W*r+15*W^2*r^2/K)*r
    let Hm := (24*W*r+6*W^2*r^2/K)*r
    let Hg := 2*A*r^2*W
    let D := Mamp*Dv+2*(L/K)*Hg+Ds*Hs+Dm*Hm
    let P := fun y : Jet K T × Jet K T =>
      (C • v+S (scalarSourceMap β G (value y.1) (value y.2)),
       M (magneticSourceMap G (value y.1) (value y.2)))
    let Pt := fun y : Jet K T × Jet K T =>
      (C • vm+Sm (scalarSourceMap β Gm (value y.1) (value y.2)),
       Mm (magneticSourceMap Gm (value y.1) (value y.2)))
    (∀ F, Xq (S F) ≤ L/K*Yq F) → (∀ F, Xq (Sm F) ≤ L/K*Yq F) →
    (∀ F, Xq (M F) ≤ L/K*Yq F) → (∀ F, Xq (Mm F) ≤ L/K*Yq F) →
    (∀ F, Xq (S F-Sm F) ≤ Ds/R*Y F) →
    (∀ F, Xq (M F-Mm F) ≤ Dm/R*Y F) → Xq (v-vm) ≤ Dv/R →
    X z.1+X z.2 ≤ r → X zt.1+X zt.2 ≤ r → X u.1+X u.2 ≤ r →
    P z = z → Pt zt = zt →
    Xq ((Pt u).1-u.1)+Xq ((Pt u).2-u.2) ≤ H*Real.exp (-(c/4)*T^2) →
    Xq (z.1-u.1)+Xq (z.2-u.2) ≤ ((3/2:ℝ)*(D+H))/R := by
  intro ha X Xq Y Yq r W Hs Hm Hg D P Pt hS hSm hM hMm hSc hMc hv hz hzt hu hfix hfixt htail
  have hpq : p ≤ p+2 := by linarith
  have hcp : p ≤ 2*c*K^2 := hpq.trans hcut
  have hr : 0 ≤ r := mul_nonneg hε (Real.rpow_nonneg (by linarith only [hK]) _)
  have hLip := finite_comparison_contraction hK hc hpq hcut (by norm_num : (0:ℝ) ≤ 6)
    hε hβ hL hlarge G hG S M hS hM (C • v) z.1 z.2 zt.1 zt.2 hz hzt
  have hLipt := finite_comparison_contraction hK hc hpq hcut (by norm_num : (0:ℝ) ≤ 6)
    hε hβ hL hlarge Gm hGm Sm Mm hSm hMm (C • vm) zt.1 zt.2 u.1 u.2 hzt hu
  have hmap := finite_nonlinear_map_comparison hK hc hcp (by norm_num : (0:ℝ) ≤ 6)
    hr hβ (zero_lt_one.trans_le hR) hA hL hDs hDm hDv hC G Gm hGm hdef
    S Sm M Mm v vm zt.1 zt.2 hS hM hSc hMc hv hzt
  have hmap' : Xq ((P zt).1-(Pt zt).1)+Xq ((P zt).2-(Pt zt).2) ≤ D/R := by
    simpa only [show (2:ℝ)*6=12 by norm_num,show (4:ℝ)*6=24 by norm_num] using hmap
  exact (finite_limiting_comparison_of_residuals ha P Pt z zt u hfix hfixt
    hLip hLipt hmap' htail).trans
      (residual_comparison_le_inv_radius hR hH htailrate)

end GiantVortex.NonlinearLeft
end
