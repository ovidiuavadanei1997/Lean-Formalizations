module

public import GiantVortex.HalfLineIntegralParameterContinuity
public import GiantVortex.HalfLineForcingEnvelope
public import GiantVortex.HalfLineGaussianWeakContinuity
public import GiantVortex.GaussianScalarHalfLine

/-! Actual scalar response jets vary continuously in a weaker Gaussian norm.
The uniform forcing envelope and spatial frame estimates supply every tail. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ScalarHalfLine
open ScalarReductionOfOrder

set_option backward.isDefEq.respectTransparency false in
theorem continuous_response_in_weaker_rate {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {K c c' p B H : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hgap : c' < c) (hp : 0 ≤ p)
    (hcut : p ≤ c/2*K^2) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (d dp V : A → ℝ → ℝ)
    (hdc : Continuous (fun t : A × ℝ => d t.1 t.2))
    (hdpc : Continuous (fun t : A × ℝ => dp t.1 t.2))
    (hpos : ∀ a x, 0 < d a x)
    (hd : ∀ a x, K ≤ x → HasDerivWithinAt (d a) (dp a x) (Ici K) x)
    (hdp : ∀ a x, K ≤ x → HasDerivWithinAt (dp a) (V a x*d a x) (Ici K) x)
    (hdK : ∀ a, d a K = 1)
    (hratio : ∀ a x, K ≤ x → ∀ s, x ≤ s → d a s/d a x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ a x, K ≤ x → |dp a x| ≤ B*(1+x)*d a x)
    (F : A → C(Ici K,ℝ)) (hF : Continuous (fun t : A × Ici K => F t.1 t.2)) :
    let ha : -1 < K := by linarith only [hK]
    let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p)
    let Ew := HalfLineC1.Jet K (HalfLineGaussian.weight ha c' p) (HalfLineGaussian.derivativeWeight ha c' p)
    (∀ a x, |F a x| ≤ H*HalfLineGaussian.derivativeWeight ha c p x) →
    ∀ z : A → E,
      (∀ a x, HalfLineC1.value (z a) x = response (d a) (companion (d a) K) (HalfLineC1.extend (F a)) K x) →
    ∀ I : E →L[ℝ] Ew,
      (∀ u x, HalfLineC1.value (I u) x = HalfLineC1.value u x ∧
        HalfLineC1.velocity (I u) x = HalfLineC1.velocity u x) →
      Continuous (fun a => I (z a)) := by
  intro ha E Ew hbound z hz I hI
  have hFs := fun a => HalfLineGaussian.forcing_bound_extend ha (F a) (hbound a)
  have hprop : ∀ a,
      (∀ x : Ici K, HalfLineC1.velocity (z a) x = responseJet (d a) (dp a)
        (companion (d a) K) (companionJet (d a) (dp a) K) (HalfLineC1.extend (F a)) K x) ∧
      ‖z a‖ ≤ (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c/K)*H := by
    intro a
    obtain ⟨u,hu,hn,_⟩ := exists_scalar_response_jet hK hc hp hcut hB hH
      (hd a) (hdp a) (hdK a) (fun x _ => hpos a x) (hratio a) (hjet a)
      (HalfLineC1.extend (F a)).continuous.continuousOn (hFs a)
    have heq : z a = u := HalfLineC1.ext_value
      (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      (fun x => (hz a x).trans (hu x).1.symm)
    rw [heq]
    exact ⟨fun x => (hu x).2,hn⟩
  obtain ⟨b,hb,_hmb,hbval⟩ := exists_common_gaussian_forcing_envelope hK hc hcut hH
  have hFb : ∀ a x, K ≤ x → |HalfLineC1.extend (F a) x| ≤ b x := by
    intro a x hx
    exact (congrArg abs (HalfLineC1.extend_coe (F a) ⟨x,hx⟩)).trans_le
      ((hbound a ⟨x,hx⟩).trans_eq (hbval ⟨x,hx⟩).symm)
  have hdle : ∀ a x, K ≤ x → |d a x| ≤ 1 := by
    intro a x hx
    have hh := hratio a K le_rfl x hx
    rw [hdK a,div_one] at hh
    rw [abs_of_pos (hpos a x)]
    exact hh.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc])
        (sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans hK) hx 2))))
  have hprod : ∀ a x, K ≤ x → |d a x*HalfLineC1.extend (F a) x| ≤ b x := by
    intro a x hx
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right (hdle a x hx) (abs_nonneg _)).trans_eq
      (one_mul _)).trans (hFb a x hx)
  have hcomp := continuous_joint_companion d dp K hdc hdpc (fun a x => (hpos a x).ne')
  have hresp := continuous_joint_scalar_response d dp
    (fun a => companion (d a) K) (fun a => companionJet (d a) (dp a) K)
    (fun a => HalfLineC1.extend (F a)) hdc hdpc hcomp.1 hcomp.2
    (continuous_extend_family F hF) b hb hprod
  exact HalfLineGaussian.continuous_in_weaker_rate ha hgap z (fun a => (hprop a).2)
    (hresp.1.congr (fun t => (hz t.1 t.2).symm))
    (hresp.2.congr (fun t => ((hprop t.1).1 t.2).symm)) I hI

end GiantVortex.ScalarHalfLine
end
