module

public import GiantVortex.GaussianScalarHalfLine
public import GiantVortex.HalfLineGaussianForcing
public import GiantVortex.HalfLineWeightedJetAlgebra
public import GiantVortex.HalfLineGreenLinearity

/-! The noncompact scalar inverse as a bounded linear operator on normalized
continuous forcing, with the literal Green characterization. -/

noncomputable section
public section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace GiantVortex.ScalarHalfLine
open ScalarReductionOfOrder

theorem existsUnique_bounded_scalar_green {K c p B : ℝ} {V d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c/2)*K^2) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x, d s/d x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let F := fun q : Ici K →ᵇ ℝ => HalfLineC1.extend (dw*q.toContinuousMap)
    ∃! S : (Ici K →ᵇ ℝ) →L[ℝ] E,
      (∀ q x, HalfLineC1.value (S q) x = response d (companion d K) (F q) K x) ∧
      ∀ q, ‖S q‖ ≤ (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c/K)*‖q‖ := by
  intro ha w dw E F
  have hF : ∀ q : Ici K →ᵇ ℝ, ∀ s ∈ Ici K,
      |F q s| ≤ ‖q‖*((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))) := fun q =>
    HalfLineGaussian.forcing_bound_extend ha (dw*q.toContinuousMap) (fun x => by
      change |dw x*q x| ≤ ‖q‖*dw x
      rw [abs_mul,abs_of_pos (HalfLineGaussian.derivativeWeight_pos ha c p x)]
      exact (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm x)
        (HalfLineGaussian.derivativeWeight_pos ha c p x).le).trans_eq (mul_comm _ _))
  have hex : ∀ q : Ici K →ᵇ ℝ, ∃ z : E,
      (∀ x, HalfLineC1.value z x = response d (companion d K) (F q) K x) ∧
      ‖z‖ ≤ (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c/K)*‖q‖ := fun q => by
    obtain ⟨z,hz,hn,_⟩ := exists_scalar_response_jet hK hc hp hcut hB (norm_nonneg q)
      hd hdp hdK hpos hratio hjet (F q).continuous.continuousOn (hF q)
    exact ⟨z,fun x => (hz x).1,hn⟩
  choose S hS hn using hex
  have hi : ∀ q : Ici K →ᵇ ℝ, IntegrableOn (fun s => d s*F q s) (Ici K) := fun q =>
    integrable_model_mul_forcing hK hc hcut (fun x hx => (hd x hx).continuousWithinAt)
      hdK hpos (hratio K le_rfl) (F q).continuous.continuousOn (hF q)
  have hell : ContinuousOn (companion d K) (Ici K) := fun x hx =>
    ((companion_jets hd hdp (fun y hy => (hpos y hy).ne') x hx).1).continuousWithinAt
  have hFadd : ∀ q r : Ici K →ᵇ ℝ, (F (q+r) : ℝ → ℝ) = fun s => F q s+F r s := by
    intro q r
    funext s
    change dw _*(q _+r _) = dw _*q _+dw _*r _
    exact mul_add _ _ _
  have hadd : ∀ q r : Ici K →ᵇ ℝ, S (q+r) = S q+S r := by
    intro q r
    apply HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
    intro x
    rw [HalfLineC1.value_add,ContinuousMap.add_apply,hS,hS,hS,hFadd]
    exact response_add
      (((hell.mul (F q).continuous.continuousOn).mono (fun _ hy => hy.1)).intervalIntegrable_of_Icc x.property)
      (((hell.mul (F r).continuous.continuousOn).mono (fun _ hy => hy.1)).intervalIntegrable_of_Icc x.property)
      ((hi q).mono_set (Ici_subset_Ici.mpr x.property))
      ((hi r).mono_set (Ici_subset_Ici.mpr x.property))
  have hFsmul : ∀ t : ℝ, ∀ q : Ici K →ᵇ ℝ, (F (t • q) : ℝ → ℝ) = fun s => t*F q s := by
    intro t q
    funext s
    change dw _*(t*q _) = t*(dw _*q _)
    exact mul_left_comm _ _ _
  have hsmul : ∀ t : ℝ, ∀ q : Ici K →ᵇ ℝ, S (t • q) = t • S q := by
    intro t q
    apply HalfLineC1.ext_value (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
    intro x
    rw [HalfLineC1.value_smul,ContinuousMap.smul_apply,smul_eq_mul,hS,hS,hFsmul]
    exact response_const_mul _ _ _ _ _ _
  let SL : (Ici K →ᵇ ℝ) →ₗ[ℝ] E :=
    { toFun := S, map_add' := hadd, map_smul' := hsmul }
  refine ⟨SL.mkContinuous _ hn, ⟨hS,hn⟩, fun T hT => ?_⟩
  exact ContinuousLinearMap.ext (fun q => HalfLineC1.ext_value
    (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
    (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
    (fun x => (hT.1 q x).trans (hS q x).symm))

end GiantVortex.ScalarHalfLine
end
