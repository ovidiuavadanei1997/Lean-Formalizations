module

public import GiantVortex.RightControlCanonical
public import GiantVortex.Frozen.ExteriorBesselV1

/-! Proposition 8.2 supplies the physical tail and a ball radius chosen
before the common contraction. We use its actual Volterra fixed point. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

private theorem compact_interval_cover (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ I : Set (Ioo (0:ℝ) 4), IsCompact I ∧ OrdConnected I ∧ J ⊆ I := by
  by_cases hj : J.Nonempty
  · obtain ⟨a,_,ha⟩ := hJ.exists_isMinOn hj continuous_id.continuousOn
    obtain ⟨b,_,hb⟩ := hJ.exists_isMaxOn hj continuous_id.continuousOn
    exact ⟨Icc a b, Subtype.isCompact_iff.mpr (by rw [image_subtype_val_Icc]; exact isCompact_Icc),
      ordConnected_Icc,fun _ hx => ⟨ha hx,hb hx⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp hj]
    exact ⟨∅,isCompact_empty,inferInstance,Subset.rfl⟩

theorem physical_tail_in_ball (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ Y : Ioi (0 : ℝ), ∃ N : ℕ, ∃ hN : 2 ≤ N, ∃ b : ℝ, 0 < b ∧
    ∀ K : Ioi (0 : ℝ), (Y:ℝ) ≤ (K:ℝ) →
    ∀ (β : Ioo (0:ℝ) 4), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let hnpos := (by decide : 0 < 2).trans_le (hN.trans hn)
        let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius (hN.trans hn) β.property.1 hU hmin,
          ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1⟩
        let Φ := fun y : ℝ => U.1 ((R:ℝ)+y)
        let Γ := fun y : ℝ => (n:ℝ) / ((R:ℝ)+y) * U.2 ((R:ℝ)+y)
        ∃ a c : ℝ, ∃ v : ExteriorC2Space β K,
          0 < exteriorMagneticCoefficient n hnpos R a ∧ 0 < exteriorScalarCoefficient β R c ∧
          ‖v‖ ≤ b ∧ ExteriorVolterraRelation n hnpos R (exteriorMagneticCoefficient n hnpos R a)
            (exteriorScalarCoefficient β R c) v v ∧
          ExteriorBesselCoefficients n hnpos R (exteriorMagneticCoefficient n hnpos R a)
            (exteriorScalarCoefficient β R c) v ∧
          ∀ y : Ici (K:ℝ), fieldG v 0 y = Γ y ∧ fieldH v 0 y = 1 - Φ y := by
  obtain ⟨I,hI,ho,hsub⟩ := compact_interval_cover J hJ
  obtain ⟨_,_,h⟩ := exterior_bessel I hI ho
  obtain ⟨Y,N,hN,b,hb,_,_,hp⟩ := h ∅ Bornology.isBounded_empty
  refine ⟨Y,N,hN,b,hb,?_⟩
  intro K hK β hβ n hn U hU hmin hnpos R Φ Γ
  obtain ⟨T,ht,_,_,a,c,v,ha,hc,_,hv,hv',_,hw,hg⟩ :=
    hp β (hsub hβ) n hn U hU hmin K hK
  have he := ht a c v
  rw [hv'] at he
  exact ⟨a,c,v,ha,hc,mem_closedBall_zero_iff.mp hv,he,hw,hg⟩

end GiantVortex.RightTail
end
