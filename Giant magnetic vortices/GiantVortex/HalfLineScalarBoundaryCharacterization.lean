module

public import GiantVortex.WeberGaussianBoundaryCharacterization
public import GiantVortex.HalfLineRepresentativeLimits
public import GiantVortex.HalfLineJetDerivativeIdentification

/-! The scalar integral equation is equivalent to the full intrinsic boundary class. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.HalfLineC1
open ScalarReductionOfOrder ScalarHalfLine

theorem scalar_integral_iff_boundary {K c p B A β C : ℝ} {w dw : C(Ici K, ℝ)} {d dp F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c/2)*K^2)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hβ : 0 < β)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp ((β*x^2-β)*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hdlim : Tendsto d atTop (𝓝 0))
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x, d s/d x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (hFc : ContinuousOn F (Ici K))
    (hF : ∀ s ∈ Ici K, |F s| ≤ A*((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))))
    (z : Jet K w dw) :
    (∀ x : Ici K, value z x = C*d x+response d (companion d K) F K x) ↔
    (value z ⟨K,le_rfl⟩ = C ∧
      (∃ v : ℝ → ℝ, (∀ x : Ici K, v x = velocity z x) ∧
        ∀ x : Ici K, HasDerivWithinAt v ((β*(x:ℝ)^2-β)*value z x+F x) (Ici K) (x:ℝ)) ∧
      Tendsto (value z) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0)) := by
  let u := fun x => C*d x+response d (companion d K) F K x
  let up := fun x => C*dp x+responseJet d dp (companion d K) (companionJet d dp K) F K x
  have hmodel := (gaussian_boundary_iff_response hK hc hp hcut hB hA hβ hd hdp hdK hpos
    hdlim hratio hjet hFc hF u up).mpr (fun _ _ => ⟨rfl,rfl⟩)
  constructor
  · intro hz
    have hv := velocity_eq_of_value z hz (fun x hx => (hmodel.1 x hx).1)
    exact ⟨(hz ⟨K,le_rfl⟩).trans hmodel.2.1, ⟨up, fun x => (hv x).symm,
      fun x => ((hmodel.1 x x.property).2).congr_deriv
        (congrArg (fun a:ℝ => (β*(x:ℝ)^2-β)*a+F x) (hz x).symm)⟩,
      (tendsto_representative_iff (fun x => (hz x).symm)).mp hmodel.2.2⟩
  · rintro ⟨hzK, ⟨v, hv, hdv⟩, hzlim⟩
    have hraw : ∀ x ∈ Ici K,
        HasDerivWithinAt (extend (value z)) (v x) (Ici K) x ∧
        HasDerivWithinAt v ((β*x^2-β)*extend (value z) x+F x) (Ici K) x :=
      fun x hx => ⟨(hasDerivWithinAt_extend_of_mem z.property ⟨x,hx⟩).congr_deriv (hv ⟨x,hx⟩).symm,
        (hdv ⟨x,hx⟩).congr_deriv (congrArg (fun a:ℝ => (β*x^2-β)*a+F x)
          (extend_coe (value z) ⟨x,hx⟩).symm)⟩
    have heq := (gaussian_boundary_iff_response hK hc hp hcut hB hA hβ hd hdp hdK hpos
      hdlim hratio hjet hFc hF (extend (value z)) v).mp
      ⟨hraw, (extend_coe (value z) ⟨K,le_rfl⟩).trans hzK,
        (tendsto_representative_iff (extend_coe (value z))).mpr hzlim⟩
    exact fun x => (extend_coe (value z) x).symm.trans (heq x x.property).1

end GiantVortex.HalfLineC1
end
