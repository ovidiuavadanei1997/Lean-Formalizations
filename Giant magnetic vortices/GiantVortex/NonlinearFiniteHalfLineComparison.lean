module

public import GiantVortex.HalfLineNonlinearTruncationResidual
public import GiantVortex.NonlinearTwoMapComparison
public import GiantVortex.TruncatedNonlinearFixedPoint
public import GiantVortex.HalfLineGaussianRestriction
public import GiantVortex.ChartComparisonPointwise

/-! Comparison of literal finite and half-line nonlinear fixed points.
The omitted-tail constant is selected before the coupling, frames, radius,
amplitude, backgrounds and profiles; all three points stay in the original ball. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open IntervalC1 ScalarReductionOfOrder

theorem exists_uniform_finite_halfLine_comparison {K c p B L ε : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p+2 ≤ c/2*K^2)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hlarge : 3*(6*L*6*ε+21*L*ε^2) ≤ K) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let r := ε*(1+K)^(-p)
    ∃ H : ℝ, 0 ≤ H ∧ ∀ β Cph C T R A Ds Dm Dv Mamp : ℝ,
    |β| ≤ 4 → ∀ hKT : K < T, 1 ≤ R → 0 ≤ A → 0 ≤ Ds → 0 ≤ Dm → 0 ≤ Dv →
    |C| ≤ Mamp → (∀ t : ℝ, |t-Cph| ≤ Cph/2 → |t| *(4+2*B) ≤ ε/3) →
    |C-Cph| ≤ Cph/2 → Real.exp (-(c/4)*T^2) ≤ 1/R^2 →
    ∀ G : C(Icc K T,ℝ), (∀ x, |G x| ≤ 6*(1+(x:ℝ))) →
    ∀ Ginf : C(Ici K,ℝ), (∀ x, |Ginf x| ≤ 6*(1+(x:ℝ))) →
    ∀ Gm : C(Icc K T,ℝ), (∀ x : Icc K T, Gm x = Ginf ⟨x,x.property.1⟩) →
    (∀ x, |G x-Gm x| ≤ A/R*(1+(x:ℝ))^2) →
    ∀ d dp : ℝ → ℝ, d K = 1 →
    (∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x) → ContinuousOn dp (Ici K) →
    (∀ x ∈ Ici K, 0 < d x) →
    (∀ x ∈ Ici K, ∀ s ∈ Ici x, d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2))) →
    (∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x) →
    ∀ S Sm M : C(Icc K T,ℝ) →ₗ[ℝ] Jet K T,
    (∀ F x, value (Sm F) x = ScalarMixedGreenCalculus.response d (companion d K)
      (IccExtend hKT.le F) K T x) →
    let Mm := ContinuousIntervalMagneticLimit.linearMap hKT
    let X := IntervalGaussian.jetNorm ha c p
    let Xq := IntervalGaussian.jetNorm ha c (p+2)
    let Y := IntervalGaussian.sourceNorm ha c p
    let Yq := IntervalGaussian.sourceNorm ha c (p+2)
    (∀ F, X (Sm F) ≤ L/K*Y F) → (∀ F, X (Mm F) ≤ L/K*Y F) →
    (∀ F, Xq (S F) ≤ L/K*Yq F) → (∀ F, Xq (Sm F) ≤ L/K*Yq F) →
    (∀ F, Xq (M F) ≤ L/K*Yq F) → (∀ F, Xq (Mm F) ≤ L/K*Yq F) →
    (∀ F, Xq (S F-Sm F) ≤ Ds/R*Y F) → (∀ F, Xq (M F-Mm F) ≤ Dm/R*Y F) →
    ∀ v : Jet K T, (∀ vm : Jet K T, (∀ x, value vm x = d x) → Xq (v-vm) ≤ Dv/R) →
    ∀ φ h : HalfLineC1.Jet K w dw, ‖φ‖+‖h‖ ≤ r →
    (∀ x : Ici K, HalfLineC1.value φ x = C*d x+
      ScalarHalfLine.response d (companion d K)
        (HalfLineC1.extend (scalarSourceMap β Ginf (HalfLineC1.value φ) (HalfLineC1.value h))) K x ∧
      HalfLineC1.value h x = ∫ s in Ici (x:ℝ),(s-x)*
        HalfLineC1.extend (magneticSourceMap Ginf (HalfLineC1.value φ) (HalfLineC1.value h)) s) →
    ∀ z : Jet K T × Jet K T, X z.1+X z.2 ≤ r →
    z.1 = C • v+S (scalarSourceMap β G (value z.1) (value z.2)) →
    z.2 = M (magneticSourceMap G (value z.1) (value z.2)) →
    let W := (1+K)^p
    let Hs := (12*W*r+15*W^2*r^2/K)*r
    let Hm := (24*W*r+6*W^2*r^2/K)*r
    let Hg := 2*A*r^2*W
    let D := Mamp*Dv+2*(L/K)*Hg+Ds*Hs+Dm*Hm
    ∀ x : Icc K T,
      |value z.1 x-HalfLineC1.value φ ⟨x,x.property.1⟩|+
      (1+(x:ℝ))⁻¹*|velocity z.1 x-HalfLineC1.velocity φ ⟨x,x.property.1⟩|+
      |value z.2 x-HalfLineC1.value h ⟨x,x.property.1⟩|+
      (1+(x:ℝ))⁻¹*|velocity z.2 x-HalfLineC1.velocity h ⟨x,x.property.1⟩| ≤
        (2*((3/2:ℝ)*(D+H))*(1+K)^2)/R*IntervalGaussian.weight ha (c/2) p x := by
  intro ha w dw r
  have hr : 0 ≤ r := mul_nonneg hε (Real.rpow_nonneg (by linarith only [hK]) _)
  obtain ⟨H,hH,htail⟩ := exists_uniform_nonlinear_truncation_residual
    (q := p+2) hK hc (by linarith only [hp]) hcut hB (by norm_num : (0:ℝ) ≤ 6) hr
  refine ⟨H,hH,?_⟩
  intro β Cph C T R A Ds Dm Dv Mamp hβ hKT hR hA hDs hDm hDv hC hphase hCph htailrate
    G hG Ginf hGinf Gm hGm hdef d dp hdK hd hdp hpos hratio hjet S Sm M hSm
    Mm X Xq Y Yq hSmp hMmp hSq hSmq hMq hMmq hSc hMc v hv φ h hball hfix z hz hzs hzm W Hs Hm Hg D
  have hwide : p+2 ≤ 2*c*K^2 := hcut.trans (by nlinarith only [hc.le,sq_nonneg K])
  have hpc : p ≤ 2*c*K^2 := (by linarith : p ≤ p+2).trans hwide
  have hGmf : ∀ x, |Gm x| ≤ 6*(1+(x:ℝ)) := fun x => by rw [hGm x]; exact hGinf _
  have hdbound : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)) := by
    intro x hx
    rw [abs_of_pos (hpos x hx)]
    have hh := hratio K le_rfl x hx
    rw [hdK,div_one] at hh
    exact hh.trans (ScalarMixedGaussianWeightedBound.exp_rate_mono
      (by linarith only [hc] : c ≤ 4*c) (zero_le_one.trans hK) hx)
  obtain ⟨vm,hvm,htrunc⟩ := existsUnique_truncated_fixedPoint_of_bounds hK hKT hc hp hpc hB
    (by norm_num : (0:ℝ) ≤ 6) hε hβ hL hlarge hd hdp hdbound
    (fun x hx => by simpa only [abs_of_pos (hpos x hx)] using hjet x hx)
    hphase Gm hGmf Sm Mm hSmp hMmp
  obtain ⟨zt,hzt,_hztUnique⟩ := (htrunc C hCph).2
  obtain ⟨φr,hφr,hφn⟩ := HalfLineGaussian.exists_restricted_jet (T := T) ha φ
  obtain ⟨hrj,hhr,hhn⟩ := HalfLineGaussian.exists_restricted_jet (T := T) ha h
  have hrestr : X φr+X hrj ≤ r := (add_le_add hφn hhn).trans hball
  have htailb := htail β hβ Ginf hGinf d dp hd hpos
    (fun x hx s _hs hxs => hratio x hx s hxs) hjet φ h hball C hfix
    T hKT Gm hGm Sm hSm vm φr hrj (fun x => (hvm x).1)
    (fun x => (hφr x).1) (fun x => (hhr x).1)
  have htotal : Xq (z.1-φr)+Xq (z.2-hrj) ≤ ((3/2:ℝ)*(D+H))/R :=
    nonlinear_two_map_comparison hK hc hwide hε hβ hR hA hL hDs hDm hDv hC hH
      hlarge htailrate G Gm hG hGmf hdef S Sm M Mm v vm z zt (φr,hrj)
      hSq hSmq hMq hMmq hSc hMc (hv vm (fun x => (hvm x).1)) hz hzt.1 hrestr
      (Prod.ext hzs.symm hzm.symm) (Prod.ext hzt.2.1.symm hzt.2.2.symm) htailb
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hDe : 0 ≤ (3/2:ℝ)*(D+H) := by
    simpa only [zero_mul] using (le_div_iff₀ hRp).mp
      ((add_nonneg (jetNorm_nonneg _ _ _ _ _) (jetNorm_nonneg _ _ _ _ _)).trans htotal)
  have hcut2 : 2 ≤ c*K^2 := by nlinarith only [hcut,hp]
  intro x
  have h1 := comparison_norm_implies_pointwise hK hc hcut2 hDe hRp (z.1-φr)
    ((le_add_of_nonneg_right (jetNorm_nonneg _ _ _ _ _)).trans htotal) x
  have h2 := comparison_norm_implies_pointwise hK hc hcut2 hDe hRp (z.2-hrj)
    ((le_add_of_nonneg_left (jetNorm_nonneg _ _ _ _ _)).trans htotal) x
  change |value z.1 x-value φr x|+(1+(x:ℝ))⁻¹*|velocity z.1 x-velocity φr x| ≤ _ at h1
  change |value z.2 x-value hrj x|+(1+(x:ℝ))⁻¹*|velocity z.2 x-velocity hrj x| ≤ _ at h2
  rw [(hφr x).1,(hφr x).2] at h1
  rw [(hhr x).1,(hhr x).2] at h2
  convert add_le_add h1 h2 using 1 <;> ring

end GiantVortex.NonlinearLeft
end
