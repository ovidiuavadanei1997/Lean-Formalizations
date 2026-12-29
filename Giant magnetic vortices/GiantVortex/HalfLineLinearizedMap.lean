module

public import GiantVortex.HalfLineMapDerivativeValues
public import GiantVortex.HalfLineGaussianSourceSmooth
public import GiantVortex.HalfLineScalarBoundedOperator
public import GiantVortex.HalfLineMagneticBoundedOperator
public import GiantVortex.NormalizedGaussianHomogeneous

/-! The smooth half-line map retains the literal normalized forcing of its
Fréchet derivative. Bounded Green operators commute with differentiation. -/

noncomputable section
public section
open Set MeasureTheory
open scoped BoundedContinuousFunction ContDiff
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

private local instance {K : ℝ} {w dw : C(Ici K, ℝ)} :
    NormedSpace ℝ (WithLp 1 ((HalfLineC1.Jet K w dw) × (HalfLineC1.Jet K w dw))) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem exists_linearized_halfLine_map {K c p B BG β : ℝ} {V d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c/2)*K^2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x, d s/d x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ BG*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    ∃ P : ℝ × State → State, ContDiff ℝ ∞ P ∧
      (∀ C z x,
        HalfLineC1.value (P (C,z)).fst x = C*d x +
          ScalarHalfLine.response d (companion d K)
            (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
        HalfLineC1.value (P (C,z)).snd x = ∫ s in Ici (x:ℝ), (s-x)*
          HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) s) ∧
      ∀ z u : State, ∃ Fs Fm : Ici K →ᵇ ℝ,
        (∀ x : Ici K,
          dw x*Fs x =
            (2*G x*HalfLineC1.value z.snd x+(HalfLineC1.value z.snd x)^2+
              3*β*(HalfLineC1.value z.fst x)^2)*HalfLineC1.value u.fst x+
              2*(G x+HalfLineC1.value z.snd x)*HalfLineC1.value z.fst x*HalfLineC1.value u.snd x ∧
          dw x*Fm x = 4*(G x+HalfLineC1.value z.snd x)*HalfLineC1.value z.fst x*
            HalfLineC1.value u.fst x+2*(HalfLineC1.value z.fst x)^2*HalfLineC1.value u.snd x) ∧
        ∀ x : Ici K,
          HalfLineC1.value ((fderiv ℝ (fun v => P (0,v)) z) u).fst x =
            ScalarHalfLine.response d (companion d K)
              (HalfLineC1.extend (dw*Fs.toContinuousMap)) K x ∧
          HalfLineC1.value ((fderiv ℝ (fun v => P (0,v)) z) u).snd x =
            ∫ t in Ici (x:ℝ), (t-x)*HalfLineC1.extend (dw*Fm.toContinuousMap) t := by
  intro ha w dw E State
  obtain ⟨S,hS,_⟩ := ScalarHalfLine.existsUnique_bounded_scalar_green hK hc hp hcut hB
    hd hdp hdK hpos hratio hjet
  obtain ⟨M,hM,_⟩ := GaussianHalfLine.existsUnique_bounded_magnetic_green hK hc hcut
  obtain ⟨Ns,Nm,hNs,hNm,hN⟩ := exists_smooth_normalized_sources hK hc
    (hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)])) hBG β G hG
  have hgauss : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)) := fun x hx =>
    (abs_of_pos (hpos x hx)).trans_le ((show d x ≤ Real.exp (-(2*c)*(x^2-K^2)) from by
      simpa only [hdK,div_one] using hratio K le_rfl x hx).trans
      (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : c ≤ 2*c) (zero_le_one.trans hK) hx))
  obtain ⟨v,hv,_⟩ := exists_halfLine_homogeneous hK hp hB hd
    (fun x hx => (hdp x hx).continuousWithinAt) hgauss
    (fun x hx => (hjet x hx).trans_eq (by rw [abs_of_pos (hpos x hx)]))
  let e : State ≃L[ℝ] E × E := WithLp.prodContinuousLinearEquiv 1 ℝ E E
  let P : ℝ × State → State := fun t => e.symm (t.1 • v+S (Ns t.2),M (Nm t.2))
  refine ⟨P,?_,?_,?_⟩
  · exact e.symm.contDiff.comp
      (((contDiff_fst.smul_const v).add (S.contDiff.comp (hNs.comp contDiff_snd))).prodMk
        (M.contDiff.comp (hNm.comp contDiff_snd)))
  · intro C z x
    have hFs : HalfLineC1.extend (dw*(Ns z).toContinuousMap) =
        HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) :=
      congrArg HalfLineC1.extend (ContinuousMap.ext (fun y => (hN z y).1))
    have hFm : HalfLineC1.extend (dw*(Nm z).toContinuousMap) =
        HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) :=
      congrArg HalfLineC1.extend (ContinuousMap.ext (fun y => (hN z y).2))
    change HalfLineC1.value (C • v+S (Ns z)) x = _ ∧ HalfLineC1.value (M (Nm z)) x = _
    constructor
    · rw [HalfLineC1.value_add,ContinuousMap.add_apply,HalfLineC1.value_smul,
        ContinuousMap.smul_apply,smul_eq_mul,(hv x).1,hS.1]
      exact congrArg (fun F : C(ℝ,ℝ) => C*d x+ScalarHalfLine.response d (companion d K) F K x) hFs
    · rw [hM.1]
      exact congrArg (fun F : C(ℝ,ℝ) => ∫ s in Ici (x:ℝ), (s-x)*F s) hFm

  · intro z u
    obtain ⟨Fs,Fm,hF,hs,hm⟩ := halfLine_map_derivative_values_of_sources G S M v Ns Nm hNs hNm hN z u
    refine ⟨Fs,Fm,hF,fun x => ⟨?_,?_⟩⟩
    · change HalfLineC1.value ((fderiv ℝ (fun y => P (0,y)) z) u).fst x = _
      rw [hs]
      exact hS.1 Fs x
    · change HalfLineC1.value ((fderiv ℝ (fun y => P (0,y)) z) u).snd x = _
      rw [hm]
      exact hM.1 Fm x

end GiantVortex.NonlinearLeft
end
