module

public import GiantVortex.GaussianScalarHalfLine
public import GiantVortex.GaussianMagneticHalfLineJet
public import GiantVortex.HalfLineWeightedJetAlgebra

/-! Subtraction for the actual noncompact Green formulas. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarHalfLine

theorem response_sub {d ell F G : ℝ → ℝ} {K x : ℝ}
    (hF0 : IntervalIntegrable (fun s => ell s * F s) volume K x)
    (hG0 : IntervalIntegrable (fun s => ell s * G s) volume K x)
    (hF1 : IntegrableOn (fun s => d s * F s) (Ici x))
    (hG1 : IntegrableOn (fun s => d s * G s) (Ici x)) :
    response d ell (fun s => F s - G s) K x =
      response d ell F K x - response d ell G K x := by
  simp only [response, mul_sub, intervalIntegral.integral_sub hF0 hG0, integral_sub hF1 hG1]
  ring

theorem scalar_response_sub_bound {K c p B AF AG A : ℝ} {V d dp F G : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c / 2) * K ^ 2)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x * d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      d s / d x ≤ Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B * (1 + x) * d x)
    (hFc : ContinuousOn F (Ici K)) (hGc : ContinuousOn G (Ici K))
    (hF : ∀ s ∈ Ici K, |F s| ≤ AF * ((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))))
    (hG : ∀ s ∈ Ici K, |G s| ≤ AG * ((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))))
    (hsub : ∀ s ∈ Ici K, |F s-G s| ≤ A * ((1+s)^(p+1)*Real.exp (-c*(s^2-K^2)))) :
    let ha : -1 < K := by linarith only [hK]
    ∀ z u : HalfLineC1.Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p),
      (∀ x : Ici K, HalfLineC1.value z x = response d (ScalarReductionOfOrder.companion d K) F K x) →
      (∀ x : Ici K, HalfLineC1.value u x = response d (ScalarReductionOfOrder.companion d K) G K x) →
      ‖z-u‖ ≤ (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c/K)*A := by
  intro ha z u hz hu
  obtain ⟨v, hv, hn, _⟩ := exists_scalar_response_jet hK hc hp hcut hB hA
    hd hdp hdK hpos hratio hjet (hFc.sub hGc) hsub
  have hi := And.intro
    (integrable_model_mul_forcing hK hc hcut (fun x hx => (hd x hx).continuousWithinAt)
      hdK hpos (hratio K le_rfl) hFc hF)
    (integrable_model_mul_forcing hK hc hcut (fun x hx => (hd x hx).continuousWithinAt)
      hdK hpos (hratio K le_rfl) hGc hG)
  have hell : ContinuousOn (ScalarReductionOfOrder.companion d K) (Ici K) :=
    fun x hx => ((companion_jets hd hdp (fun y hy => (hpos y hy).ne') x hx).1).continuousWithinAt
  have heq : z-u = v := HalfLineC1.ext_value
    (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
    (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne') (fun x =>
      (congrArg (fun f : C(Ici K, ℝ) => f x) (HalfLineC1.value_sub z u)).trans
        ((congrArg₂ (fun a b : ℝ => a-b) (hz x) (hu x)).trans
          ((response_sub
            (((hell.mul hFc).mono (fun _ hy => hy.1)).intervalIntegrable_of_Icc x.property)
            (((hell.mul hGc).mono (fun _ hy => hy.1)).intervalIntegrable_of_Icc x.property)
            (hi.1.mono_set (Ici_subset_Ici.mpr x.property))
            (hi.2.mono_set (Ici_subset_Ici.mpr x.property))).symm.trans (hv x).1.symm)))
  exact (congrArg norm heq).trans_le hn

end GiantVortex.ScalarHalfLine
end
