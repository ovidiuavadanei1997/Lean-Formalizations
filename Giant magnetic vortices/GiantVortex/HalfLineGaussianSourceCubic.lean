module

public import GiantVortex.HalfLineGaussianSourceCoefficients
public import GiantVortex.CubicSourceDerivativeIdentity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The literal normalized sources retain an exact finite-difference formula
for their directional derivatives, in the same forcing space. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction ContDiff
namespace GiantVortex.NonlinearLeft

private local instance {K : ℝ} {w dw : C(Ici K, ℝ)} :
    NormedSpace ℝ (WithLp 1 ((HalfLineC1.Jet K w dw) × (HalfLineC1.Jet K w dw))) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem exists_cubic_smooth_normalized_sources {K c p B : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2*c*K^2) (hB : 0 ≤ B)
    (β : ℝ) (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ B*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    ∃ Ns Nm : State → (Ici K →ᵇ ℝ),
      ContDiff ℝ ∞ Ns ∧ ContDiff ℝ ∞ Nm ∧
      (∀ z u : State,
        HasDerivAt (fun t : ℝ => Ns (z+t • u))
          ((4/3:ℝ) • (Ns (z+(1/2:ℝ) • u)-Ns (z-(1/2:ℝ) • u))-
            (1/6:ℝ) • (Ns (z+u)-Ns (z-u))) 0 ∧
        HasDerivAt (fun t : ℝ => Nm (z+t • u))
          ((4/3:ℝ) • (Nm (z+(1/2:ℝ) • u)-Nm (z-(1/2:ℝ) • u))-
            (1/6:ℝ) • (Nm (z+u)-Nm (z-u))) 0) ∧
      ∀ z x,
        dw x * Ns z x = scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd) x ∧
        dw x * Nm z x = magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd) x := by
  intro ha w dw E State
  obtain ⟨A,D,hAD,_hA,_hD⟩ := exists_normalized_source_coefficients hK hc hcut hB G hG
  let Q : E →L[ℝ] (Ici K →ᵇ ℝ) :=
    (WithLp.fstL (p := 1) (𝕜 := ℝ) (α := Ici K →ᵇ ℝ) (β := Ici K →ᵇ ℝ)).comp
      (HalfLineC1.jetSubmodule K w dw).subtypeL
  let a : State →L[ℝ] (Ici K →ᵇ ℝ) := Q.comp (WithLp.fstL (p := 1) (𝕜 := ℝ) ..)
  let b : State →L[ℝ] (Ici K →ᵇ ℝ) := Q.comp (WithLp.sndL (p := 1) (𝕜 := ℝ) ..)
  have haSmooth : ContDiff ℝ ∞ (fun z : State => a z) := a.contDiff
  have hbSmooth : ContDiff ℝ ∞ (fun z : State => b z) := b.contDiff
  let Ns : State → (Ici K →ᵇ ℝ) := fun z =>
    (2:ℝ) • (A*b z*a z) + D*(b z)^2*a z + β • (D*(a z)^3)
  let Nm : State → (Ici K →ᵇ ℝ) := fun z =>
    (2:ℝ) • (A*(a z)^2+D*b z*(a z)^2)
  refine ⟨Ns,Nm,?_,?_,?_,?_⟩
  · exact ((((contDiff_const.mul hbSmooth).mul haSmooth).const_smul (2:ℝ)).add
      ((contDiff_const.mul (hbSmooth.pow 2)).mul haSmooth)).add
        ((contDiff_const.mul (haSmooth.pow 3)).const_smul β)
  · exact (((contDiff_const.mul (haSmooth.pow 2)).add
      ((contDiff_const.mul hbSmooth).mul (haSmooth.pow 2))).const_smul (2:ℝ))
  · exact source_directional_derivative_finite_difference a b A D β
  · intro z x
    change ((1+(x:ℝ))*w x)*(2*(A x*(b z) x*(a z) x)+D x*((b z) x)^2*(a z) x+
        β*(D x*((a z) x)^3)) =
        (2*G x*(w x*(b z) x)+(w x*(b z) x)^2+β*(w x*(a z) x)^2)*(w x*(a z) x) ∧
      ((1+(x:ℝ))*w x)*(2*(A x*((a z) x)^2+D x*(b z) x*((a z) x)^2)) =
        2*((G x+w x*(b z) x)*(w x*(a z) x)^2)
    have hx : 1+(x:ℝ) ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one ((zero_le_one.trans hK).trans x.property)).ne'
    have hADx : A x = G x*w x/(1+(x:ℝ)) ∧ D x = (w x)^2/(1+(x:ℝ)) := hAD x
    rw [hADx.1,hADx.2]
    constructor <;> field_simp [hx]

end GiantVortex.NonlinearLeft
end
