module

public import GiantVortex.ScalarConjugationWeightedBound
public import GiantVortex.MixedOperatorKernelRepresentation
public import GiantVortex.ScalarMixedGaussianWeightedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal mixed inverse satisfies the conjugated estimates directly from
its homogeneous frame. No kernel estimate is assumed by the conclusion. -/

noncomputable section
public section
open Set
namespace GiantVortex.ScalarMixedConjugationBound
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem of_literal_formula {K T R B c : ℝ} {V d dp : ℝ → ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hhalf : 2*T ≤ R) (hc : 0 < c) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x*d x) (Icc K T) x)
    (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (hratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B*(1+x)*d x)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x) :
    ∃ Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
        (∀ x : Icc K T, Fhalf x = (R-x)^(1/2 : ℝ)*F x) ∧
        (∀ x : Icc K T, value (Shat F) x = (R-x)^(-1/2 : ℝ)*value (S Fhalf) x)) ∧
      let C := 1/(4*c)+B/(4*c)+(B/(4*c)+1)
      ∀ p : ℝ, 0 ≤ p → p ≤ c*K^2 → ∀ F : C(Icc K T, ℝ),
        IntervalGaussian.jetNorm (by linarith only [hK]) c p (Shat F) ≤
          (32*C/(c*K))*IntervalGaussian.sourceNorm (by linarith only [hK]) c p F ∧
        IntervalGaussian.jetNorm (by linarith only [hK]) c p (Shat F-S F) ≤
          (8*(C/c+2*C)/(c*K*R))*IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hpos x hx).ne'
  have hdc : ContinuousOn d (Icc K T) := fun x hx => (hd x hx).continuousWithinAt
  have hdpc : ContinuousOn dp (Icc K T) := fun x hx => (hdp x hx).continuousWithinAt
  let dJ := ofFunctions d dp hdc hdpc hd
  let ellJ := ofFunctions (companion d K) (companionJet d dp K)
    (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne)
    (fun _x hx => hasDerivWithinAt_companion hd hne hx)
  have hdJ : ∀ x : Icc K T, value dJ x = d x ∧ velocity dJ x = dp x :=
    fun _ => ⟨rfl, rfl⟩
  have hellJ : ∀ x : Icc K T, value ellJ x = companion d K x ∧
      velocity ellJ x = companionJet d dp K x := fun _ => ⟨rfl, rfl⟩
  have hSeq : S = mixedIntegralOperator hKT dJ ellJ :=
    ContinuousIntervalMixedInverse.eq_mixedIntegralOperator_of_values hKT hdc hdpc
      (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne)
      hd (fun _x hx => hasDerivWithinAt_companion hd hne hx) S hS
  let d0 := IccExtend hKT.le (value dJ)
  let dp0 := IccExtend hKT.le (velocity dJ)
  let ell0 := IccExtend hKT.le (value ellJ)
  let ellp0 := IccExtend hKT.le (velocity ellJ)
  let G := fun (x : Icc K T) s => ScalarMixedKernelIntegral.kernel d0 ell0 x s
  let H := fun (x : Icc K T) s => ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s
  obtain ⟨Shat, hchar, hbound⟩ := exists_conjugation_weighted_bounds hKT hK hhalf S G H
    (fun F x => hSeq ▸ mixedIntegralOperator_kernel_representation hKT dJ ellJ F x)
  have hr : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s/d x ≤ 1*Real.exp (-(2*(2*c))*(s^2-x^2)) := fun x hx s hs hxs => by
    simpa only [one_mul, show 2*(2*c)=4*c by ring] using hratio x hx s hs hxs
  obtain ⟨hC, hv, _hl, _hr, hj, _hjump⟩ :=
    ScalarMixedKernelGaussianEstimate.gaussian_envelopes hK (mul_pos (by norm_num) hc)
      zero_le_one hB hdc hpos hr hjet
  refine ⟨Shat, hchar, fun p hp hpcut F => ?_⟩
  apply hbound c p _ hc hp hpcut
  · simpa only [one_pow, one_mul, mul_one, show 2*(2*c)=4*c by ring] using hC
  · intro x s hs
    simpa only [G, d0, ell0, ScalarMixedKernelIntegral.kernel,
      IccExtend_of_mem hKT.le (value dJ) x.property,
      IccExtend_of_mem hKT.le (value dJ) hs,
      IccExtend_of_mem hKT.le (value ellJ) x.property,
      IccExtend_of_mem hKT.le (value ellJ) hs,
      (hdJ x).1, (hdJ ⟨s, hs⟩).1, (hellJ x).1, (hellJ ⟨s, hs⟩).1,
      one_pow, one_mul, mul_one,
      show 2*(2*c)=4*c by ring, neg_mul] using hv x x.property s hs
  · intro x s hs
    simpa only [H, d0, dp0, ell0, ellp0, ScalarMixedKernelIntegral.jetKernel,
      IccExtend_of_mem hKT.le (value dJ) hs,
      IccExtend_of_mem hKT.le (velocity dJ) x.property,
      IccExtend_of_mem hKT.le (value ellJ) hs,
      IccExtend_of_mem hKT.le (velocity ellJ) x.property,
      (hdJ ⟨s, hs⟩).1, (hdJ x).2, (hellJ ⟨s, hs⟩).1, (hellJ x).2,
      one_pow, one_mul, mul_one,
      show 2*(2*c)=4*c by ring, neg_mul] using hj x x.property s hs

end GiantVortex.ScalarMixedConjugationBound
end
