module

public import GiantVortex.ScalarNonlinearTailEstimate
public import GiantVortex.GreenTruncationIdentities
public import GiantVortex.IntervalGaussianCoordinateNorm
public import GiantVortex.IntervalJetDerivativeIdentification

/-! The scalar finite-minus-half-line Green residual in the literal sum of
weighted value and derivative suprema. Its derivative is recovered from the
intrinsic jet, including both endpoints. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem scalar_truncation_residual_norm {K c q B A : ℝ} {d dp F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hpos : ∀ s ∈ Ici K, 0 < d s)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici K, x ≤ s →
      d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (hF : ContinuousOn F (Ici K))
    (hFb : ∀ s ∈ Ici K, |F s| ≤ A*Real.exp (-(3*c/2)*s^2)) :
    let H := (1/(4*c)+(B/(4*c)+1))*A*
      (∫ s in Ici (1:ℝ), Real.exp (-(c/4)*s^2))
    0 ≤ H ∧ ∀ T : ℝ, ∀ hKT : K < T, ∀ z : IntervalC1.Jet K T,
      (∀ x : Icc K T, IntervalC1.value z x =
        ScalarMixedGreenCalculus.response d (companion d K) F K T x-
          ScalarHalfLine.response d (companion d K) F K x) →
      IntervalGaussian.jetNorm (by linarith only [hK] : -1 < K) c q z ≤
        (2*H)*Real.exp (-(c/4)*T^2) := by
  intro H
  have hdc : ContinuousOn d (Ici K) := fun x hx => (hd x hx).continuousWithinAt
  have hb := scalar_nonlinear_tail_bounds hK hc hq hB hA hdc hpos hratio hjet hF hFb
  have hi := scalar_source_product_integrable hK hc hA hdc hpos hratio hF hFb
  refine ⟨hb.1,?_⟩
  intro T hKT z hz
  have hv : ∀ x : Icc K T, IntervalC1.value z x =
      companion d K x*(∫ s in Ici T,d s*F s) := fun x =>
    (hz x).trans (scalar_green_truncation_identity (dp := dp) (ellp := companionJet d dp K)
      hi x.property.1 x.property.2).1
  have hj : ∀ x : Icc K T, IntervalC1.velocity z x =
      companionJet d dp K x*(∫ s in Ici T,d s*F s) :=
    IntervalC1.velocity_eq_of_value hKT z hv (fun x hx =>
      (hasDerivWithinAt_companion
        (fun y hy => (hd y hy.1).mono Icc_subset_Ici_self)
        (fun y hy => (hpos y hy.1).ne') hx).mul_const _)
  have hn := IntervalGaussian.jetNorm_le_twice_of_coordinate_bound (zero_le_one.trans hK)
    (mul_nonneg hb.1 (Real.exp_pos _).le) z
    (fun x => (congrArg abs (hv x)).trans_le (hb.2 T x x.property.1 x.property.2).1)
    (fun x => (congrArg abs (hj x)).trans_le (hb.2 T x x.property.1 x.property.2).2)
  exact hn.trans_eq (by ring)

end GiantVortex.NonlinearLeft
end
