module

public import GiantVortex.HalfLineNonlinearWeakContinuity
public import GiantVortex.HalfLineNonlinearMapCubic
public import GiantVortex.HalfLineMapReweighting
public import GiantVortex.AffineChartDerivativeEquation
public import GiantVortex.WeightedCubicChartContinuity
public import GiantVortex.HalfLineNonlinearMapBounds

/-! Joint continuity of the actual integral charts and their supplied amplitude
derivatives in a fixed weaker Gaussian norm. Every parameter-continuity input
below concerns the normalized scalar frame and the affine background. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

private local instance {K : ℝ} {w dw : C(Ici K,ℝ)} :
    NormedSpace ℝ (WithLp 1 (HalfLineC1.Jet K w dw × HalfLineC1.Jet K w dw)) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem continuous_halfLine_chart_and_derivative {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {K c c' p B BG L ε : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hc' : 0 < c') (hgap : c' < c) (hp : 0 ≤ p)
    (hcut : p ≤ c'/2*K^2) (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hε : 0 < ε)
    (hL : 0 ≤ L)
    (hLs : 8*(1/(2*c')+B/(2*c')+(B/(2*c')+1))/c' ≤ L)
    (hLm : 8/c'^2+2/c' ≤ L) (hlarge : 3*(6*L*BG*ε+21*L*ε^2) ≤ K)
    (β : A → ℝ) (hβc : Continuous β) (hβ : ∀ a, |β a| ≤ 4)
    (d dp V : A → ℝ → ℝ)
    (hdc : Continuous (fun t : A × ℝ => d t.1 t.2))
    (hdpc : Continuous (fun t : A × ℝ => dp t.1 t.2))
    (hpos : ∀ a x, 0 < d a x)
    (hd : ∀ a x, K ≤ x → HasDerivWithinAt (d a) (dp a x) (Ici K) x)
    (hdp : ∀ a x, K ≤ x → HasDerivWithinAt (dp a) (V a x*d a x) (Ici K) x)
    (hdK : ∀ a, d a K = 1)
    (hratio : ∀ a x, K ≤ x → ∀ t, x ≤ t → d a t/d a x ≤ Real.exp (-(2*c)*(t^2-x^2)))
    (hjet : ∀ a x, K ≤ x → |dp a x| ≤ B*(1+x)*d a x)
    (G : A → C(Ici K,ℝ)) (hGc : Continuous (fun t : A × Ici K => G t.1 t.2))
    (hG : ∀ a x, |G a x| ≤ BG*(1+(x:ℝ)))
    (s : A → Set ℝ) (hs : ∀ a, UniqueDiffOn ℝ (s a))
    (C : A → ℝ) (hC : Continuous C) (hCs : ∀ a, C a ∈ s a) :
    let ha : -1 < K := by linarith only [hK]
    let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p)
    let F := HalfLineC1.Jet K (HalfLineGaussian.weight ha c' p) (HalfLineGaussian.derivativeWeight ha c' p)
    let S := WithLp 1 (E × E)
    let T := WithLp 1 (F × F)
    let r := ε*(1+K)^(-p)
    ∀ I : E →L[ℝ] F,
      (∀ u x, HalfLineC1.value (I u) x = HalfLineC1.value u x ∧
        HalfLineC1.velocity (I u) x = HalfLineC1.velocity u x) →
    ∀ J : S →L[ℝ] T,
      (∀ z, (J z).fst = I z.fst ∧ (J z).snd = I z.snd) →
      (∀ z, ‖J z‖ ≤ ‖z‖) →
    ∀ Z D : A → ℝ → S,
      (∀ a t, t ∈ s a → HasDerivWithinAt (Z a) (D a t) (s a) t) →
      (∀ a t, t ∈ s a → ‖Z a t‖ ≤ r/2) →
      (∀ a t, t ∈ s a → ∀ x,
        HalfLineC1.value (Z a t).fst x = t*d a x+
          ScalarHalfLine.response (d a) (companion (d a) K)
            (HalfLineC1.extend (scalarSourceMap (β a) (G a)
              (HalfLineC1.value (Z a t).fst) (HalfLineC1.value (Z a t).snd))) K x ∧
        HalfLineC1.value (Z a t).snd x = ∫ u in Ici (x:ℝ), (u-x)*
          HalfLineC1.extend (magneticSourceMap (G a)
            (HalfLineC1.value (Z a t).fst) (HalfLineC1.value (Z a t).snd)) u) →
      Continuous (fun a => J (Z a (C a))) ∧ Continuous (fun a => J (D a (C a))) := by
  intro ha E F S T r I hI J hJ hJn Z D hD hZn hEq
  have hcutc : p ≤ c/2*K^2 := hcut.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hgap] : c'/2 ≤ c/2) (sq_nonneg K))
  have hratio' : ∀ a x, K ≤ x → ∀ t, x ≤ t →
      d a t/d a x ≤ Real.exp (-(2*c')*(t^2-x^2)) := fun a x hx t ht =>
    (hratio a x hx t ht).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono
      (by linarith only [hgap] : 2*c' ≤ 2*c) ((zero_le_one.trans hK).trans hx) ht)
  choose P hPs _hPc hP using fun a => exists_cubic_smooth_halfLine_map (β := β a)
    hK hc hp hcutc hB hBG (hd a) (hdp a) (hdK a) (fun x _ => hpos a x)
    (hratio a) (hjet a) (G a) (hG a)
  choose Pw hPws hPwc hPw using fun a => exists_cubic_smooth_halfLine_map (β := β a)
    hK hc' hp hcut hB hBG (hd a) (hdp a) (hdK a) (fun x _ => hpos a x)
    (hratio' a) (hjet a) (G a) (hG a)
  have hw := fun x => (HalfLineGaussian.weight_pos ha c p x).ne'
  have hdw := fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne'
  have hww := fun x => (HalfLineGaussian.weight_pos ha c' p x).ne'
  have hdww := fun x => (HalfLineGaussian.derivativeWeight_pos ha c' p x).ne'
  have hcomm : ∀ a t z, Pw a (t,J z) = J (P a (t,z)) := fun a =>
    halfLine_maps_commute_with_reweighting hww hdww (d a) (G a) I
      (fun z x => (hI z x).1) J hJ (P a) (Pw a) (hP a) (hPw a)
  have hJpair : ∀ z, J z = WithLp.toLp 1 (I z.fst,I z.snd) := fun z =>
    (WithLp.ext_iff 1).mpr (Prod.ext (hJ z).1 (hJ z).2)
  have hgauss : ∀ a x, K ≤ x → |d a x| ≤ Real.exp (-c*(x^2-K^2)) := by
    intro a x hx
    rw [abs_of_pos (hpos a x)]
    have hh := hratio a K le_rfl x hx
    rw [hdK a,div_one] at hh
    exact hh.trans (ScalarMixedGaussianWeightedBound.exp_rate_mono
      (by linarith only [hc] : c ≤ 2*c) (zero_le_one.trans hK) hx)
  choose v hv hvn using fun a => exists_halfLine_homogeneous hK hp hB (hd a)
    (fun x hx => (hdp a x hx).continuousWithinAt) (hgauss a)
    (fun x hx => (hjet a x hx).trans_eq (by rw [abs_of_pos (hpos a x)]))
  let vS : A → S := fun a => WithLp.toLp 1 (v a,0)
  have hJv : ∀ a, J (vS a) = WithLp.toLp 1 (I (v a),(0:F)) := by
    intro a
    rw [hJpair]
    change WithLp.toLp 1 (I (v a),I (0:E)) = WithLp.toLp 1 (I (v a),(0:F))
    rw [map_zero]
  have hrestrict : Continuous (fun t : A × Ici K => (t.1,(t.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hvc : Continuous (fun a => I (v a)) := HalfLineGaussian.continuous_in_weaker_rate ha hgap v hvn
    ((hdc.comp hrestrict).congr (fun t => (hv t.1 t.2).1.symm))
    ((hdpc.comp hrestrict).congr (fun t => (hv t.1 t.2).2.symm)) I hI
  have hvSc : Continuous (fun a => J (vS a)) :=
    ((WithLp.prod_continuous_toLp 1 _ _).comp (hvc.prodMk continuous_const)).congr
      (fun a => (hJv a).symm)
  let Q := fun a u => Pw a (0,u)
  have hQs : ∀ a, ContDiff ℝ 1 (Q a) := fun a =>
    ((hPws a).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have haff : ∀ a t u, Pw a (t,u) = t • J (vS a)+Q a u := by
    intro a t u
    rw [hJv a]
    exact halfLine_map_affine hww hdww (G a) (d a) (I (v a))
      (fun x => (hI (v a) x).1.trans (hv a x).1) (Pw a) (hPw a) t u
  have hfix : ∀ a t, t ∈ s a → t • J (vS a)+Q a (J (Z a t)) = J (Z a t) := by
    intro a t ht
    rw [← haff,hcomm]
    apply congrArg J
    apply (WithLp.ext_iff 1).mpr
    apply Prod.ext
    · apply HalfLineC1.ext_value hw hdw
      intro x
      exact (hP a t (Z a t) x).1.trans (hEq a t ht x).1.symm
    · apply HalfLineC1.ext_value hw hdw
      intro x
      exact (hP a t (Z a t) x).2.trans (hEq a t ht x).2.symm
  have hlinear : ∀ a, J (D a (C a)) = J (vS a)+
      (fderiv ℝ (Q a) (J (Z a (C a)))) (J (D a (C a))) := by
    intro a
    exact affine_chart_derivative_equation (hCs a) (hs a _ (hCs a))
      (J (vS a)) (Q a) (fun t => J (Z a t)) (J (D a (C a)))
      (J.hasFDerivAt.comp_hasDerivWithinAt _ (hD a _ (hCs a)))
      _ (((hQs a).differentiable_one _).hasFDerivAt) (hfix a)
  apply continuous_weighted_cubic_chart_and_derivative J hJn
    (mul_pos hε (Real.rpow_pos_of_pos (by linarith only [hK]) _)) C hC vS
    (fun a => Z a (C a)) (fun a => D a (C a)) hvSc
    (fun a => hZn a _ (hCs a)) Q hQs
  · intro a z u hz hu
    exact halfLine_map_lipschitz_of_values hK hc' hp hcut hB hBG (hβ a) hε.le hL hLs hLm hlarge
      (hd a) (hdp a) (hdK a) (fun x _ => hpos a x) (hratio' a) (hjet a) (G a) (hG a)
      (Pw a) (hPw a) 0 z u hz hu
  · intro M hM z hzn hzc
    have hzpair : Continuous (fun a => WithLp.toLp 1 (I (z a).fst,I (z a).snd)) :=
      hzc.congr (fun a => hJpair (z a))
    have hcont := continuous_halfLine_map_in_weaker_rate hK hc hgap hp hcutc hB hBG hM
      β hβc hβ d dp V hdc hdpc hpos hd hdp hdK hratio hjet G hGc hG I hI z hzn hzpair
      (fun _ => 0) continuous_const P hP
    exact hcont.congr (fun a => (hJpair (P a (0,z a))).symm.trans (hcomm a 0 (z a)).symm)
  · exact hPwc
  · exact fun a => hfix a _ (hCs a)
  · exact hlinear

end GiantVortex.NonlinearLeft
end
