module

public import GiantVortex.FiniteNonlinearBackgroundDefect
public import GiantVortex.FiniteNonlinearSourceBallBound
import Mathlib.Tactic.Abel

/-! The finite/model map residual follows from the homogeneous comparison,
the literal affine-background defect, and the scalar/magnetic Green
comparisons. All inputs are tested on the original strong ball. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem finite_nonlinear_map_comparison {K T c p B r β R A L Ds Dm Dv Mamp C : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2*c*K^2)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hβ : |β| ≤ 4) (hR : 0 < R)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hDs : 0 ≤ Ds) (hDm : 0 ≤ Dm)
    (hDv : 0 ≤ Dv) (hC : |C| ≤ Mamp)
    (G Gm : C(Icc K T,ℝ)) (hGm : ∀ x, |Gm x| ≤ B*(1+(x:ℝ)))
    (hG : ∀ x, |G x-Gm x| ≤ A/R*(1+(x:ℝ))^2)
    (S Sm M Mm : C(Icc K T,ℝ) →ₗ[ℝ] Jet K T) (v vm φ h : Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Xq := IntervalGaussian.jetNorm ha c (p+2)
    let Y := IntervalGaussian.sourceNorm ha c p
    let Yq := IntervalGaussian.sourceNorm ha c (p+2)
    let W := (1+K)^p
    let Hs := (2*B*W*r+15*W^2*r^2/K)*r
    let Hm := (4*B*W*r+6*W^2*r^2/K)*r
    let Hg := 2*A*r^2*W
    (∀ F, Xq (S F) ≤ L/K*Yq F) → (∀ F, Xq (M F) ≤ L/K*Yq F) →
    (∀ F, Xq (S F-Sm F) ≤ Ds/R*Y F) → (∀ F, Xq (M F-Mm F) ≤ Dm/R*Y F) →
    Xq (v-vm) ≤ Dv/R → X φ+X h ≤ r →
    Xq ((C • v+S (scalarSourceMap β G (value φ) (value h)))-
      (C • vm+Sm (scalarSourceMap β Gm (value φ) (value h))))+
    Xq (M (magneticSourceMap G (value φ) (value h))-
      Mm (magneticSourceMap Gm (value φ) (value h))) ≤
      (Mamp*Dv+2*(L/K)*Hg+Ds*Hs+Dm*Hm)/R := by
  intro ha X Xq Y Yq W Hs Hm Hg hS hM hSc hMc hv hball
  have hsources := finite_source_ball_bounds hK hc hcut hB hr hβ Gm hGm φ h hball
  have hdefect := finite_background_source_bounds (β := β) hK hc hcut hr hA hR G Gm hG φ h hball
  let Ns := scalarSourceMap β G (value φ) (value h)
  let Nsm := scalarSourceMap β Gm (value φ) (value h)
  let Nm := magneticSourceMap G (value φ) (value h)
  let Nmm := magneticSourceMap Gm (value φ) (value h)
  have hLK : 0 ≤ L/K := div_nonneg hL (zero_le_one.trans hK)
  have hdiff : ∀ (U Um : C(Icc K T,ℝ) →ₗ[ℝ] Jet K T) (F Fm : C(Icc K T,ℝ)) (D H : ℝ),
      0 ≤ D → (∀ f, Xq (U f) ≤ L/K*Yq f) →
      (∀ f, Xq (U f-Um f) ≤ D/R*Y f) → Yq (F-Fm) ≤ Hg/R → Y Fm ≤ H →
      Xq (U F-Um Fm) ≤ L/K*(Hg/R)+D/R*H := by
    intro U Um F Fm D H hD hU hUc hdelta hsource
    have he : U F-Um Fm = U (F-Fm)+(U Fm-Um Fm) := by rw [map_sub]; abel
    have hb : Xq (U F-Um Fm) ≤ Xq (U (F-Fm))+Xq (U Fm-Um Fm) :=
      (congrArg Xq he).trans_le (jetNorm_add_le _ _ _ _ _ _)
    exact hb.trans (add_le_add ((hU _).trans (mul_le_mul_of_nonneg_left hdelta hLK))
      ((hUc _).trans (mul_le_mul_of_nonneg_left hsource (div_nonneg hD hR.le))))
  have hs : Xq (S Ns-Sm Nsm) ≤ L/K*(Hg/R)+Ds/R*Hs :=
    hdiff S Sm Ns Nsm Ds Hs hDs hS hSc hdefect.1 hsources.1
  have hm : Xq (M Nm-Mm Nmm) ≤ L/K*(Hg/R)+Dm/R*Hm :=
    hdiff M Mm Nm Nmm Dm Hm hDm hM hMc hdefect.2 hsources.2
  have he : (C • v+S Ns)-(C • vm+Sm Nsm) = C • (v-vm)+(S Ns-Sm Nsm) := by
    rw [smul_sub]
    abel
  have hvC : Xq (C • (v-vm)) ≤ Mamp*Dv/R := by
    rw [show Xq (C • (v-vm)) = |C| * Xq (v-vm) from jetNorm_smul _ _ _ _ C (v-vm)]
    exact ((mul_le_mul_of_nonneg_left hv (abs_nonneg C)).trans
      (mul_le_mul_of_nonneg_right hC (div_nonneg hDv hR.le))).trans_eq (by ring)
  have htotal : Xq ((C • v+S Ns)-(C • vm+Sm Nsm)) ≤
      Mamp*Dv/R+(L/K*(Hg/R)+Ds/R*Hs) :=
    (congrArg Xq he).trans_le ((jetNorm_add_le _ _ _ _ _ _).trans (add_le_add hvC hs))
  exact (add_le_add htotal hm).trans_eq (by ring)

end GiantVortex.NonlinearLeft
end
