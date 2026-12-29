module

public import GiantVortex.LeftJacobiRelativeJetBound
public import GiantVortex.GaussianEnvelopeFromRatio
public import GiantVortex.HalfLineGaussianEnvelope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Every member of the manuscript's exact sharp left Jacobi class has
finite norm in each weaker Gaussian jet space. No ball bound is imposed. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_cutoff_left_admissible_gaussian_jets
    (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀,hK]
      ∀ β ∈ J, ∀ c : ℝ, c < Real.sqrt (β:ℝ)/2 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
      (∃ A : ℝ, Tendsto (fun y => U.1 y /
        (|y|^((Real.sqrt (β:ℝ)-1)/2)*Real.exp (-Real.sqrt (β:ℝ)*y^2/2))) atBot (𝓝 A)) →
      Tendsto U.2 atBot (𝓝 0) → Tendsto (deriv U.2) atBot (𝓝 0) →
      ∃ φ g : HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
        (HalfLineGaussian.derivativeWeight ha c p),
        ∀ x : Ici K,
          HalfLineC1.value φ x = U.1 (-(x:ℝ)) ∧
          HalfLineC1.velocity φ x = -deriv U.1 (-(x:ℝ)) ∧
          HalfLineC1.value g x = U.2 (-(x:ℝ)) ∧
          HalfLineC1.velocity g x = -deriv U.2 (-(x:ℝ)) := by
  obtain ⟨K₀,B,hK₀,hB,hrelative⟩ := exists_uniform_left_jacobi_relative_bound J hJ
  refine ⟨K₀,hK₀,?_⟩
  intro K hK ha β hβ c hgap U hU hratio hmag hmagp
  obtain ⟨A,hA⟩ := hratio
  have hratio' : Tendsto (fun x : ℝ => U.1 (-x)/
      (x^((Real.sqrt (β:ℝ)-1)/2)*Real.exp (-(Real.sqrt (β:ℝ)/2)*x^2))) atTop (𝓝 A) := by
    apply (hA.comp tendsto_neg_atTop_atBot).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [Function.comp_def,abs_neg,abs_of_nonneg hx,neg_sq]
    congr 3
    ring
  have hsmall := GaussianPolynomialAbsorption.eventually_quadratic_abs_bound_of_ratio hgap hratio'
  let f : ℝ → ℝ := fun x => |U.1 (-x)|+|U.2 (-x)|+|deriv U.1 (-x)|+|deriv U.2 (-x)|
  have hup : Continuous (deriv U.1) :=
    by simpa only [iteratedDeriv_one] using hU.1.continuous_iteratedDeriv 1 (by norm_num)
  have hvp : Continuous (deriv U.2) :=
    by simpa only [iteratedDeriv_one] using hU.2.1.continuous_iteratedDeriv 1 (by norm_num)
  have hf : Continuous f :=
    (((hU.1.continuous.comp continuous_neg).abs.add
      (hU.2.1.continuous.comp continuous_neg).abs).add
      (hup.comp continuous_neg).abs).add (hvp.comp continuous_neg).abs
  have ht : ∀ᶠ x : ℝ in atTop, |f x| ≤ B*Real.exp (-c*x^2) := by
    filter_upwards [eventually_ge_atTop K₀,hsmall] with x hx hs
    have h := hrelative x hx β hβ U hU ⟨A,hA⟩ hmag hmagp
    rw [abs_of_nonneg (show 0 ≤ f x by dsimp only [f]; positivity)]
    exact h.trans ((mul_assoc B _ _).le.trans
      (mul_le_mul_of_nonneg_left hs hB.le))
  obtain ⟨D,hD,hbound⟩ := GaussianPolynomialAbsorption.exists_gaussian_bound_of_eventually
    hf.continuousOn ht (K := K)
  have hj1 (x : ℝ) : HasDerivAt (fun t => U.1 (-t)) (-deriv U.1 (-x)) x := by
    simpa only [Function.comp_def,mul_neg_one] using
      ((hU.1.differentiable (by norm_num) (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg)
  have hj2 (x : ℝ) : HasDerivAt (fun t => U.2 (-t)) (-deriv U.2 (-x)) x := by
    simpa only [Function.comp_def,mul_neg_one] using
      ((hU.2.1.differentiable (by norm_num) (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg)
  obtain ⟨φ,hφ,_hnφ⟩ := HalfLineGaussian.exists_jet_of_gaussian_envelope
    (zero_le_one.trans (hK₀.trans hK)) (le_refl c) hp hD.le
    (fun x _ => (hj1 x).hasDerivWithinAt) (hup.comp continuous_neg).neg.continuousOn
    (fun x hx => by
      have h := hbound x hx
      rw [abs_of_nonneg (show 0 ≤ f x by dsimp only [f]; positivity)] at h
      dsimp only [f] at h
      rw [abs_neg]
      constructor <;> linarith only [h,abs_nonneg (U.1 (-x)),abs_nonneg (U.2 (-x)),
        abs_nonneg (deriv U.1 (-x)),abs_nonneg (deriv U.2 (-x))])
  obtain ⟨g,hg,_hng⟩ := HalfLineGaussian.exists_jet_of_gaussian_envelope
    (zero_le_one.trans (hK₀.trans hK)) (le_refl c) hp hD.le
    (fun x _ => (hj2 x).hasDerivWithinAt) (hvp.comp continuous_neg).neg.continuousOn
    (fun x hx => by
      have h := hbound x hx
      rw [abs_of_nonneg (show 0 ≤ f x by dsimp only [f]; positivity)] at h
      dsimp only [f] at h
      rw [abs_neg]
      constructor <;> linarith only [h,abs_nonneg (U.1 (-x)),abs_nonneg (U.2 (-x)),
        abs_nonneg (deriv U.1 (-x)),abs_nonneg (deriv U.2 (-x))])
  exact ⟨φ,g,fun x => ⟨(hφ x).1,(hφ x).2,(hg x).1,(hg x).2⟩⟩

end GiantVortex.NonlinearLeft
end
