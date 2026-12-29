module

public import GiantVortex.GaussianMagneticHalfLineJet
public import GiantVortex.HalfLineWeightedJetAlgebra

/-! The magnetic difference estimate for arbitrary Gaussian forcing. -/

public section
open Set MeasureTheory
namespace GiantVortex.GaussianHalfLine

theorem magnetic_green_sub_bound {K c p AF AG A : ℝ} {F G : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ (c / 2) * K ^ 2) (hA : 0 ≤ A)
    (hFc : ContinuousOn F (Ici K)) (hGc : ContinuousOn G (Ici K))
    (hF : ∀ s ∈ Ici K, |F s| ≤ AF * ((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))))
    (hG : ∀ s ∈ Ici K, |G s| ≤ AG * ((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))))
    (hsub : ∀ s ∈ Ici K, |F s-G s| ≤ A * ((1+s)^(p+1)*Real.exp (-c*(s^2-K^2)))) :
    let ha : -1 < K := by linarith only [hK]
    ∀ z u : HalfLineC1.Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p),
      (∀ x : Ici K, HalfLineC1.value z x = ∫ s in Ici (x : ℝ), (s-x)*F s) →
      (∀ x : Ici K, HalfLineC1.value u x = ∫ s in Ici (x : ℝ), (s-x)*G s) →
      ‖z-u‖ ≤ ((8/c^2+2/c)/K)*A := by
  intro ha z u hz hu
  obtain ⟨v, hv, hn⟩ := exists_magnetic_green_jet hc hK hcut hA (hFc.sub hGc) hsub
  have hi := And.intro (forcing_integrable_and_first_moment hc hK hcut hFc hF)
    (forcing_integrable_and_first_moment hc hK hcut hGc hG)
  have hsubint : ∀ x : Ici K,
      (∫ s in Ici (x : ℝ), (s-x)*(F s-G s)) =
        (∫ s in Ici (x : ℝ), (s-x)*F s) - (∫ s in Ici (x : ℝ), (s-x)*G s) := fun x => by
    simp only [mul_sub, integral_sub
      (MagneticHalfLine.green_integrable hi.1.1 hi.1.2 x.property)
      (MagneticHalfLine.green_integrable hi.2.1 hi.2.2 x.property)]
  have heq : z-u = v := HalfLineC1.ext_value
    (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
    (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne') (fun x =>
      (congrArg (fun f : C(Ici K, ℝ) => f x) (HalfLineC1.value_sub z u)).trans
        ((congrArg₂ (fun a b : ℝ => a-b) (hz x) (hu x)).trans
          ((hsubint x).symm.trans (hv x).1.symm)))
  exact (congrArg norm heq).trans_le hn

end GiantVortex.GaussianHalfLine
end
