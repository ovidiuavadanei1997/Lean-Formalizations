module

public import GiantVortex.HalfLineScalarWeakParameterContinuity
public import GiantVortex.HalfLineMagneticWeakParameterContinuity
public import GiantVortex.HalfLineSourceFamilyContinuity
public import GiantVortex.HalfLineWeightedJetJointEvaluation
public import GiantVortex.NormalizedGaussianHomogeneous

/-! The literal nonlinear maps are continuous on any strongly bounded family
whose physical inputs converge in a fixed weaker Gaussian norm. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

private local instance {K : ℝ} {w dw : C(Ici K,ℝ)} :
    NormedSpace ℝ (WithLp 1 (HalfLineC1.Jet K w dw × HalfLineC1.Jet K w dw)) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem continuous_halfLine_map_in_weaker_rate {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {K c c' p B BG r : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hgap : c' < c) (hp : 0 ≤ p)
    (hcut : p ≤ c/2*K^2) (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hr : 0 ≤ r)
    (β : A → ℝ) (hβc : Continuous β) (hβ : ∀ a, |β a| ≤ 4)
    (d dp V : A → ℝ → ℝ)
    (hdc : Continuous (fun t : A × ℝ => d t.1 t.2))
    (hdpc : Continuous (fun t : A × ℝ => dp t.1 t.2))
    (hpos : ∀ a x, 0 < d a x)
    (hd : ∀ a x, K ≤ x → HasDerivWithinAt (d a) (dp a x) (Ici K) x)
    (hdp : ∀ a x, K ≤ x → HasDerivWithinAt (dp a) (V a x*d a x) (Ici K) x)
    (hdK : ∀ a, d a K = 1)
    (hratio : ∀ a x, K ≤ x → ∀ s, x ≤ s → d a s/d a x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ a x, K ≤ x → |dp a x| ≤ B*(1+x)*d a x)
    (G : A → C(Ici K,ℝ)) (hGc : Continuous (fun t : A × Ici K => G t.1 t.2))
    (hG : ∀ a x, |G a x| ≤ BG*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let Ew := HalfLineC1.Jet K (HalfLineGaussian.weight ha c' p) (HalfLineGaussian.derivativeWeight ha c' p)
    let State := WithLp 1 (E × E)
    ∀ I : E →L[ℝ] Ew,
      (∀ u x, HalfLineC1.value (I u) x = HalfLineC1.value u x ∧
        HalfLineC1.velocity (I u) x = HalfLineC1.velocity u x) →
    ∀ Z : A → State, (∀ a, ‖Z a‖ ≤ r) →
      Continuous (fun a => WithLp.toLp 1 (I (Z a).fst,I (Z a).snd)) →
    ∀ C : A → ℝ, Continuous C →
    ∀ P : A → ℝ × State → State,
      (∀ a C z x,
        HalfLineC1.value (P a (C,z)).fst x = C*d a x+
          ScalarHalfLine.response (d a) (companion (d a) K)
            (HalfLineC1.extend (scalarSourceMap (β a) (G a) (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
        HalfLineC1.value (P a (C,z)).snd x = ∫ s in Ici (x:ℝ), (s-x)*
          HalfLineC1.extend (magneticSourceMap (G a) (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) s) →
      Continuous (fun a => WithLp.toLp 1 (I (P a (C a,Z a)).fst,I (P a (C a,Z a)).snd)) := by
  intro ha w dw E Ew State I hI Z hn hZ C hC P hP
  have hφ : Continuous (fun t : A × Ici K => HalfLineC1.value (Z t.1).fst t.2) :=
    (HalfLineC1.continuous_joint_value (fun a => I (Z a).fst)
      ((WithLp.continuous_fst 1 _ _).comp hZ)).congr (fun t => (hI (Z t.1).fst t.2).1)
  have hh : Continuous (fun t : A × Ici K => HalfLineC1.value (Z t.1).snd t.2) :=
    (HalfLineC1.continuous_joint_value (fun a => I (Z a).snd)
      ((WithLp.continuous_snd 1 _ _).comp hZ)).congr (fun t => (hI (Z t.1).snd t.2).1)
  have hcut2 : p ≤ 2*c*K^2 := hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)])
  obtain ⟨Hs,Hm,hHs,hHm,hFs,hFm⟩ := exists_uniform_source_family_bounds hK hc hcut2 hBG hr β hβ G hG
    (fun a => (Z a).fst) (fun a => (Z a).snd)
    (fun a => (WithLp.prod_norm_eq_of_L1 (Z a)).symm.trans_le (hn a))
  let Fs := fun a => scalarSourceMap (β a) (G a) (HalfLineC1.value (Z a).fst) (HalfLineC1.value (Z a).snd)
  let Fm := fun a => magneticSourceMap (G a) (HalfLineC1.value (Z a).fst) (HalfLineC1.value (Z a).snd)
  have hFc := continuous_source_families β G (fun a => HalfLineC1.value (Z a).fst)
    (fun a => HalfLineC1.value (Z a).snd) hβc hGc hφ hh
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
  have hrestrict : Continuous (fun t : A × Ici K => (t.1,(t.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hvc : Continuous (fun a => I (v a)) := HalfLineGaussian.continuous_in_weaker_rate ha hgap v hvn
    ((hdc.comp hrestrict).congr (fun t => (hv t.1 t.2).1.symm))
    ((hdpc.comp hrestrict).congr (fun t => (hv t.1 t.2).2.symm)) I hI
  let U : A → E := fun a => (P a (C a,Z a)).fst-C a • v a
  have hUv : ∀ a x, HalfLineC1.value (U a) x =
      ScalarHalfLine.response (d a) (companion (d a) K) (HalfLineC1.extend (Fs a)) K x := by
    intro a x
    rw [HalfLineC1.value_sub,ContinuousMap.sub_apply,HalfLineC1.value_smul,
      ContinuousMap.smul_apply,smul_eq_mul,(hv a x).1,(hP a (C a) (Z a) x).1,add_sub_cancel_left]
  have hUc := ScalarHalfLine.continuous_response_in_weaker_rate hK hc hgap hp hcut hB hHs
    d dp V hdc hdpc hpos hd hdp hdK hratio hjet Fs hFc.1 hFs U hUv I hI
  have hscalar : Continuous (fun a => I (P a (C a,Z a)).fst) :=
    (hUc.add (hC.smul hvc)).congr (fun a => by
      change I (U a)+C a • I (v a) = I (P a (C a,Z a)).fst
      rw [← map_smul,← map_add]
      exact congrArg I (sub_add_cancel _ _))
  have hmag := GaussianHalfLine.continuous_magnetic_response_in_weaker_rate hK hc hgap hcut hHm
    Fm hFc.2 hFm (fun a => (P a (C a,Z a)).snd) (fun a x => (hP a (C a) (Z a) x).2) I hI
  exact (WithLp.prod_continuous_toLp 1 _ _).comp (hscalar.prodMk hmag)

end GiantVortex.NonlinearLeft
end
