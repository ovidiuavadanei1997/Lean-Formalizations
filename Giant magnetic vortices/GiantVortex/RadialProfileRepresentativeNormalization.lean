module

public import GiantVortex.LocalH1Representative
public import GiantVortex.RadialRepresentativeEndpointLimits
public import GiantVortex.RadialRawWeakTestTransfer

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace GiantVortex.RadialRepresentativeOrdinary

/-- On the continuous positive-ray representative, the two literal local H1
presentations are equivalent. This is an ordinary carrier-identification lemma. -/
theorem continuous_local_weak_h1_iff {u : ℝ → ℝ}
    (huC : ContinuousOn u (Ioi 0)) :
    (∃ g : ℝ → ℝ,
      (∀ a b : ℝ, 0 < a → a ≤ b → MemLp u 2 (volume.restrict (Icc a b))) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → MemLp g 2 (volume.restrict (Icc a b))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, u r * deriv ψ r) = -(∫ r : ℝ, g r * ψ r))) ↔
    (∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → MemLp u 2 (volume.restrict (Icc a b))) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → MemLp (deriv u) 2 (volume.restrict (Icc a b))) := by
  constructor
  · rintro ⟨g, hu, hg, hweak⟩
    obtain ⟨C, huv, hvAC, hvC, hvD⟩ :=
      RadialH1Ordinary.local_h1_ac_representative_positive hu hg hweak
    let v : ℝ → ℝ := fun x => C + ∫ t in 1..x, g t
    have heq : EqOn u v (Ioi 0) := Measure.eqOn_open_of_ae_eq huv isOpen_Ioi huC hvC
    have hduv : deriv u =ᵐ[volume.restrict (Ioi 0)] deriv v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hevent : u =ᶠ[𝓝 x] v :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) (fun y hy => heq hy)
      exact hevent.deriv_eq
    have hdug : deriv u =ᵐ[volume.restrict (Ioi 0)] g := hduv.trans hvD
    refine ⟨?_, hu, ?_⟩
    · intro a b ha hab
      apply (hvAC a b ha hab).congr
      intro x hx
      have hx' : x ∈ Icc a b := by simpa only [uIcc_of_le hab] using hx
      exact (heq (lt_of_lt_of_le ha hx'.1)).symm
    · intro a b ha hab
      have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
      exact (memLp_congr_ae
        (ae_restrict_of_ae_restrict_of_subset hsub hdug.symm)).mp (hg a b ha hab)
  · rintro ⟨hAC, hu, hD⟩
    refine ⟨deriv u, hu, hD, ?_⟩
    intro ψ hψ hcompact hsupport
    exact RadialFirstVariationOrdinary.local_ac_weak_test_positive
      hAC hψ hcompact hsupport

/-- Raw local weak H1 data with actual source traces produce a continuous AC
representative, its actual derivative, all local L2 fields and the same traces. -/
theorem raw_profile_continuous_derivative_representative {u g : ℝ → ℝ}
    {L₀ LInf : ℝ}
    (hu : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp u 2 (volume.restrict (Icc a b)))
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp g 2 (volume.restrict (Icc a b)))
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      (∫ r : ℝ, u r * deriv ψ r) = -(∫ r : ℝ, g r * ψ r))
    (huNonneg : ∀ r : ℝ, 0 < r → 0 ≤ u r)
    (hu₀ : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 L₀))
    (huInf : Tendsto u atTop (𝓝 LInf)) :
    ∃ v : ℝ → ℝ,
      u =ᵐ[volume.restrict (Ioi 0)] v ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval v a b) ∧
      ContinuousOn v (Ioi 0) ∧
      deriv v =ᵐ[volume.restrict (Ioi 0)] g ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → MemLp v 2 (volume.restrict (Icc a b))) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → MemLp (deriv v) 2 (volume.restrict (Icc a b))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, v r * deriv ψ r) = -(∫ r : ℝ, deriv v r * ψ r)) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ v r) ∧
      Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 L₀) ∧ Tendsto v atTop (𝓝 LInf) := by
  obtain ⟨C, huv, hvAC, hvC, hvD⟩ :=
    RadialH1Ordinary.local_h1_ac_representative_positive hu hg hweak
  let v : ℝ → ℝ := fun x => C + ∫ t in 1..x, g t
  have hvL2 : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp v 2 (volume.restrict (Icc a b)) := by
    intro a b ha hab
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
    exact (memLp_congr_ae
      (ae_restrict_of_ae_restrict_of_subset hsub huv)).mp (hu a b ha hab)
  have hvDL2 : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp (deriv v) 2 (volume.restrict (Icc a b)) := by
    intro a b ha hab
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
    exact (memLp_congr_ae
      (ae_restrict_of_ae_restrict_of_subset hsub hvD.symm)).mp (hg a b ha hab)
  have hnonneg : ∀ r : ℝ, 0 < r → 0 ≤ v r :=
    RadialRegularityOrdinary.continuous_representative_closed_bound_on_open
      (U := Ioi 0) (S := Ici 0) huv hvC isOpen_Ioi (fun _ hx => hx)
      isClosed_Ici (fun r hr => huNonneg r hr)
  have hzero := RadialRegularityOrdinary.raw_limit_at_zero_transfers_to_continuous_representative
    huv hvC hu₀
  have hinfty := RadialRegularityOrdinary.raw_limit_at_infinity_transfers_to_continuous_representative
    huv hvC huInf
  refine ⟨v, huv, hvAC, hvC, hvD, hvL2, hvDL2, ?_, hnonneg, hzero, hinfty⟩
  intro ψ hψ hcompact hsupport
  exact RadialFirstVariationOrdinary.local_ac_weak_test_positive
    hvAC hψ hcompact hsupport

end GiantVortex.RadialRepresentativeOrdinary

end
