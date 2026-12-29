module

public import GiantVortex.GaussianMagneticHalfLineJet
public import GiantVortex.HalfLineGaussianForcing
public import GiantVortex.HalfLineWeightedJetAlgebra

/-! The noncompact magnetic inverse as a bounded linear map on normalized
continuous forcing, characterized by its actual first-moment integral. -/

noncomputable section
public section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace GiantVortex.GaussianHalfLine

theorem existsUnique_bounded_magnetic_green {K c p : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ (c/2)*K^2) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let F := fun q : Ici K →ᵇ ℝ => HalfLineC1.extend (dw*q.toContinuousMap)
    ∃! M : (Ici K →ᵇ ℝ) →L[ℝ] E,
      (∀ q x, HalfLineC1.value (M q) x = ∫ s in Ici (x:ℝ), (s-x)*F q s) ∧
      ∀ q, ‖M q‖ ≤ ((8/c^2+2/c)/K)*‖q‖ := by
  intro ha w dw E F
  have hF : ∀ q : Ici K →ᵇ ℝ, ∀ s ∈ Ici K,
      |F q s| ≤ ‖q‖*((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))) := fun q =>
    HalfLineGaussian.forcing_bound_extend ha (dw*q.toContinuousMap) (fun x => by
      change |dw x*q x| ≤ ‖q‖*dw x
      rw [abs_mul,abs_of_pos (HalfLineGaussian.derivativeWeight_pos ha c p x)]
      exact (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm x)
        (HalfLineGaussian.derivativeWeight_pos ha c p x).le).trans_eq (mul_comm _ _))
  have hex : ∀ q : Ici K →ᵇ ℝ, ∃ z : E,
      (∀ x, HalfLineC1.value z x = ∫ s in Ici (x:ℝ), (s-x)*F q s) ∧
      ‖z‖ ≤ ((8/c^2+2/c)/K)*‖q‖ := fun q => by
    obtain ⟨z,hz,hn⟩ := exists_magnetic_green_jet hc hK hcut (norm_nonneg q)
      (F q).continuous.continuousOn (hF q)
    exact ⟨z,fun x => (hz x).1,hn⟩
  choose M hM hn using hex
  have hi : ∀ (q : Ici K →ᵇ ℝ) (x : Ici K),
      IntegrableOn (fun s => (s-x)*F q s) (Ici (x:ℝ)) := fun q x =>
    let hi := forcing_integrable_and_first_moment hc hK hcut (F q).continuous.continuousOn (hF q)
    MagneticHalfLine.green_integrable hi.1 hi.2 x.property
  have hFadd : ∀ q r : Ici K →ᵇ ℝ, (F (q+r) : ℝ → ℝ) = fun s => F q s+F r s := by
    intro q r
    funext s
    change dw _*(q _+r _) = dw _*q _+dw _*r _
    exact mul_add _ _ _
  have hadd : ∀ q r : Ici K →ᵇ ℝ, M (q+r) = M q+M r := by
    intro q r
    apply HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
    intro x
    rw [HalfLineC1.value_add,ContinuousMap.add_apply,hM,hM,hM,hFadd]
    simp only [mul_add,integral_add (hi q x) (hi r x)]
  have hFsmul : ∀ t : ℝ, ∀ q : Ici K →ᵇ ℝ, (F (t • q) : ℝ → ℝ) = fun s => t*F q s := by
    intro t q
    funext s
    change dw _*(t*q _) = t*(dw _*q _)
    exact mul_left_comm _ _ _
  have hsmul : ∀ t : ℝ, ∀ q : Ici K →ᵇ ℝ, M (t • q) = t • M q := by
    intro t q
    apply HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
    intro x
    rw [HalfLineC1.value_smul,ContinuousMap.smul_apply,smul_eq_mul,hM,hM,hFsmul]
    simp only [mul_left_comm _ t,integral_const_mul]
  let ML : (Ici K →ᵇ ℝ) →ₗ[ℝ] E :=
    { toFun := M, map_add' := hadd, map_smul' := hsmul }
  refine ⟨ML.mkContinuous _ hn, ⟨hM,hn⟩, fun T hT => ?_⟩
  exact ContinuousLinearMap.ext (fun q => HalfLineC1.ext_value
    (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
    (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
    (fun x => (hT.1 q x).trans (hM q x).symm))

end GiantVortex.GaussianHalfLine
end
