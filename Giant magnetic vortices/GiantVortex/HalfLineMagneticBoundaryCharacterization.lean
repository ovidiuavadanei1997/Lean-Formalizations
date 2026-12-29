module

public import GiantVortex.GaussianMagneticHalfLine
public import GiantVortex.HalfLineRepresentativeLimits
public import GiantVortex.HalfLineJetDerivativeIdentification

/-! Both magnetic zero limits characterize the literal noncompact integral. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.HalfLineC1

theorem magnetic_integral_iff_boundary {K c p A : ℝ} {w dw : C(Ici K, ℝ)} {F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ (c/2)*K^2)
    (hFc : ContinuousOn F (Ici K))
    (hF : ∀ s ∈ Ici K, |F s| ≤ A*((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))))
    (z : Jet K w dw) :
    (∀ x : Ici K, value z x = ∫ s in Ici (x:ℝ), (s-x)*F s) ↔
    ((∃ v : ℝ → ℝ, (∀ x : Ici K, v x = velocity z x) ∧
        ∀ x : Ici K, HasDerivWithinAt v (F x) (Ici K) (x:ℝ)) ∧
      Tendsto (value z) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
      Tendsto (velocity z) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0)) := by
  obtain ⟨hjets, hlim, hplim, huniq⟩ :=
    GaussianHalfLine.magnetic_green_jets_limits_unique hc hK hcut hFc hF
  constructor
  · intro hz
    have hv := velocity_eq_of_value z hz (fun x hx => (hjets x hx).2.1)
    exact ⟨⟨fun x => -(∫ s in Ici x, F s), fun x => (hv x).symm,
      fun x => (hjets x x.property).2.2⟩,
      (tendsto_representative_iff (fun x => (hz x).symm)).mp hlim,
      (tendsto_representative_iff (fun x => (hv x).symm)).mp hplim⟩
  · rintro ⟨⟨v, hv, hdv⟩, hzlim, hvlim⟩
    have heq := huniq (extend (value z)) v
      (fun x hx => (hasDerivWithinAt_extend_of_mem z.property ⟨x,hx⟩).congr_deriv (hv ⟨x,hx⟩).symm)
      (fun x hx => hdv ⟨x,hx⟩)
      ((tendsto_representative_iff (extend_coe (value z))).mpr hzlim)
      ((tendsto_representative_iff hv).mpr hvlim)
    exact fun x => (extend_coe (value z) x).symm.trans (heq x x.property).1

end GiantVortex.HalfLineC1
end
