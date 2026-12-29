module

public import GiantVortex.BoundedPairMapDerivative
public import GiantVortex.NormalizedSourceDerivativeValues
public import GiantVortex.HalfLineWeightedJetTrace
public import GiantVortex.NonlinearLeftSourceMaps
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Derivatives of a pair of Green responses retain the exact normalized
source polynomials in literal weighted-jet coordinates. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction ContDiff
namespace GiantVortex.NonlinearLeft

private local instance {K : ℝ} {w dw : C(Ici K,ℝ)} :
    NormedSpace ℝ (WithLp 1 (HalfLineC1.Jet K w dw × HalfLineC1.Jet K w dw)) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem halfLine_map_derivative_values_of_sources {K β : ℝ} {w dw : C(Ici K,ℝ)}
    (G : C(Ici K,ℝ)) :
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    ∀ (S M : (Ici K →ᵇ ℝ) →L[ℝ] E) (v : E) (Ns Nm : State → (Ici K →ᵇ ℝ)),
    ContDiff ℝ ∞ Ns → ContDiff ℝ ∞ Nm →
    (∀ z x,
      dw x*Ns z x = scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd) x ∧
      dw x*Nm z x = magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd) x) →
    let e := WithLp.prodContinuousLinearEquiv 1 ℝ E E
    let P : ℝ × State → State := fun t => e.symm (t.1 • v+S (Ns t.2),M (Nm t.2))
    ∀ z u : State, ∃ Fs Fm : Ici K →ᵇ ℝ,
      (∀ x : Ici K,
        dw x*Fs x = (2*G x*HalfLineC1.value z.snd x+(HalfLineC1.value z.snd x)^2+
          3*β*(HalfLineC1.value z.fst x)^2)*HalfLineC1.value u.fst x+
          2*(G x+HalfLineC1.value z.snd x)*HalfLineC1.value z.fst x*HalfLineC1.value u.snd x ∧
        dw x*Fm x = 4*(G x+HalfLineC1.value z.snd x)*HalfLineC1.value z.fst x*
          HalfLineC1.value u.fst x+2*(HalfLineC1.value z.fst x)^2*HalfLineC1.value u.snd x) ∧
      ((fderiv ℝ (fun y => P (0,y)) z) u).fst = S Fs ∧
      ((fderiv ℝ (fun y => P (0,y)) z) u).snd = M Fm := by
  intro E State S M v Ns Nm hNs hNm hN e P z u
  let Ls := fderiv ℝ Ns z
  let Lm := fderiv ℝ Nm z
  have hns : HasFDerivAt Ns Ls z := (hNs.differentiable (by norm_num) z).hasFDerivAt
  have hnm : HasFDerivAt Nm Lm z := (hNm.differentiable (by norm_num) z).hasFDerivAt
  let A : State →L[ℝ] State := e.symm.toContinuousLinearMap.comp
    ((S.comp Ls).prod (M.comp Lm))
  have hderiv : HasFDerivAt (fun y : State => P (0,y)) A z := by
    have h := bounded_pair_map_hasFDerivAt e.symm S M Ns Nm Ls Lm z hns hnm
    simpa only [P,zero_smul,zero_add] using h
  refine ⟨Ls u,Lm u,?_,?_,?_⟩
  · intro x
    let a : State →L[ℝ] ℝ := (HalfLineC1.valueCLM x).comp (WithLp.fstL (p := 1) (𝕜 := ℝ) ..)
    let b : State →L[ℝ] ℝ := (HalfLineC1.valueCLM x).comp (WithLp.sndL (p := 1) (𝕜 := ℝ) ..)
    apply normalized_source_derivative_values a b Ns Nm Ls Lm z u x (dw x) (G x) β hns hnm
    · exact fun y => (hN y x).1
    · intro y
      exact (hN y x).2.trans (mul_assoc (2:ℝ) _ _).symm
  · rw [hderiv.fderiv]
    rfl
  · rw [hderiv.fderiv]
    rfl

end GiantVortex.NonlinearLeft
end
