module

public import GiantVortex.GaussianScalarHalfLine
public import GiantVortex.WeberNoncompactUniqueness

/-! The full raw Weber boundary class equals the normalized homogeneous mode
plus the literal noncompact response. Only value decay is assumed of competitors. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarHalfLine
open ScalarReductionOfOrder

theorem gaussian_boundary_iff_response {K c p B A β C : ℝ} {d dp F : ℝ → ℝ}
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
    (u up : ℝ → ℝ) :
    ((∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x ∧
        HasDerivWithinAt up ((β*x^2-β)*u x+F x) (Ici K) x) ∧
      u K = C ∧ Tendsto u atTop (𝓝 0)) ↔
    (∀ x ∈ Ici K,
      u x = C*d x+response d (companion d K) F K x ∧
      up x = C*dp x+responseJet d dp (companion d K) (companionJet d dp K) F K x) := by
  obtain ⟨_z, _hz, _hnorm, hzero, hjets, hlim, _hplim⟩ :=
    exists_scalar_response_jet hK hc hp hcut hB hA hd hdp hdK hpos hratio hjet hFc hF
  let v := fun x => C*d x+response d (companion d K) F K x
  let vp := fun x => C*dp x+responseJet d dp (companion d K) (companionJet d dp K) F K x
  have hv : ∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x ∧
      HasDerivWithinAt vp ((β*x^2-β)*v x+F x) (Ici K) x := fun x hx =>
    ⟨((hd x hx).const_mul C).add (hjets x hx).1,
      (((hdp x hx).const_mul C).add (hjets x hx).2).congr_deriv (by dsimp [v]; ring)⟩
  have hvK : v K = C := by dsimp only [v]; rw [hdK, hzero, mul_one, add_zero]
  have hvlim : Tendsto v atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hdlim.const_mul C).add hlim
  constructor
  · rintro ⟨hu, huK, hulim⟩
    exact weber_forced_unique hβ (fun x hx => ⟨hd x hx, hdp x hx⟩) hpos hdlim
      hu hv (huK.trans hvK.symm) hulim hvlim
  · intro heq
    refine ⟨fun x hx => ?_, (heq K le_rfl).1.trans hvK, ?_⟩
    · exact ⟨(((hv x hx).1.congr_deriv (heq x hx).2.symm).congr_of_mem
        (fun t ht => (heq t ht).1) hx),
      (((hv x hx).2.congr_deriv (congrArg (fun a:ℝ => (β*x^2-β)*a+F x)
        (heq x hx).1.symm)).congr_of_mem (fun t ht => (heq t ht).2) hx)⟩
    · exact hvlim.congr' ((eventually_ge_atTop K).mono (fun x hx => (heq x hx).1.symm))

end GiantVortex.ScalarHalfLine
end
