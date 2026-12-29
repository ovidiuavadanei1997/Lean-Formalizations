module

public import GiantVortex.HalfLineIntegralParameterContinuity
public import GiantVortex.HalfLineForcingEnvelope
public import GiantVortex.HalfLineGaussianWeakContinuity
public import GiantVortex.GaussianMagneticHalfLineJet

/-! Parameter continuity of actual first-moment response jets in a weaker weight. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.GaussianHalfLine

set_option backward.isDefEq.respectTransparency false in
theorem continuous_magnetic_response_in_weaker_rate {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {K c c' p H : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hgap : c' < c)
    (hcut : p ≤ c/2*K^2) (hH : 0 ≤ H)
    (F : A → C(Ici K,ℝ)) (hF : Continuous (fun t : A × Ici K => F t.1 t.2)) :
    let ha : -1 < K := by linarith only [hK]
    let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p)
    let Ew := HalfLineC1.Jet K (HalfLineGaussian.weight ha c' p) (HalfLineGaussian.derivativeWeight ha c' p)
    (∀ a x, |F a x| ≤ H*HalfLineGaussian.derivativeWeight ha c p x) →
    ∀ z : A → E,
      (∀ a x, HalfLineC1.value (z a) x = ∫ s in Ici (x:ℝ), (s-x)*HalfLineC1.extend (F a) s) →
    ∀ I : E →L[ℝ] Ew,
      (∀ u x, HalfLineC1.value (I u) x = HalfLineC1.value u x ∧
        HalfLineC1.velocity (I u) x = HalfLineC1.velocity u x) →
      Continuous (fun a => I (z a)) := by
  intro ha E Ew hbound z hz I hI
  have hprop : ∀ a,
      (∀ x : Ici K, HalfLineC1.velocity (z a) x = -(∫ s in Ici (x:ℝ), HalfLineC1.extend (F a) s)) ∧
      ‖z a‖ ≤ ((8/c^2+2/c)/K)*H := by
    intro a
    obtain ⟨u,hu,hn⟩ := exists_magnetic_green_jet hc hK hcut hH
      (HalfLineC1.extend (F a)).continuous.continuousOn
      (HalfLineGaussian.forcing_bound_extend ha (F a) (hbound a))
    have heq : z a = u := HalfLineC1.ext_value
      (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      (fun x => (hz a x).trans (hu x).1.symm)
    rw [heq]
    exact ⟨fun x => (hu x).2,hn⟩
  obtain ⟨b,hb,hmb,hbval⟩ := exists_common_gaussian_forcing_envelope hK hc hcut hH
  have hFb : ∀ a x, K ≤ x → |HalfLineC1.extend (F a) x| ≤ b x := by
    intro a x hx
    exact (congrArg abs (HalfLineC1.extend_coe (F a) ⟨x,hx⟩)).trans_le
      ((hbound a ⟨x,hx⟩).trans_eq (hbval ⟨x,hx⟩).symm)
  have hresp := continuous_joint_magnetic_response (fun a => HalfLineC1.extend (F a))
    (continuous_extend_family F hF) b hb hmb hFb
  exact HalfLineGaussian.continuous_in_weaker_rate ha hgap z (fun a => (hprop a).2)
    (hresp.1.congr (fun t => (hz t.1 t.2).symm))
    (hresp.2.congr (fun t => ((hprop t.1).1 t.2).symm)) I hI

end GiantVortex.GaussianHalfLine
end
