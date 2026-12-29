module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.Frozen.ScalingVirialV1
import GiantVortex.RadialRawContinuousCompetitorTransfer
import GiantVortex.RadialRawWeakTestTransfer

/-! Transfer the proved full raw Sobolev virial to each continuous radial minimizer. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialScalingOrdinary

theorem virial_identity_of_minimum {n : ℕ} (hn : 1 ≤ n) (β : Ioo (0 : ℝ) 4)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    (∫ r in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * r) * (deriv U.2 r) ^ 2) =
      ∫ r in Ioi (0 : ℝ), (β : ℝ) / 2 * r * (1 - (U.1 r) ^ 2) ^ 2 := by
  apply scaling_virial n hn β ((U.1, deriv U.1), (U.2, deriv U.2))
  · rcases hU with ⟨_hφc, _hac, hlocal, hnonneg, hφ0, ha0, hφinf, hainf,
      hmag, hgrad, hcoup, hpot⟩
    refine ⟨?_, ?_, hnonneg, hφ0, ha0, hφinf, hainf, hmag, hgrad, hcoup, hpot⟩
    · intro A B hA hAB
      exact (hlocal A B hA hAB).2.2
    · intro ψ hψ hc hs
      exact ⟨RadialFirstVariationOrdinary.local_ac_weak_test_positive
          (fun A B hA hAB => (hlocal A B hA hAB).1) hψ hc hs,
        RadialFirstVariationOrdinary.local_ac_weak_test_positive
          (fun A B hA hAB => (hlocal A B hA hAB).2.1) hψ hc hs⟩
  · intro q hq
    obtain ⟨v, hv, hvc, hwc, hvac, hdv, hdw, _hφ, _hdφ, _ha, _hda, henergy, _hmag⟩ :=
      RadialRepresentativeOrdinary.raw_admissible_continuous_derivative_representative
        (n : ℝ) (β : ℝ) q hq
    have hVad : RadialAdmissible n β (v.1.1, v.2.1) := by
      rcases hv with ⟨hlocal, _hweak, hnonneg, hφ0, ha0, hφinf, hainf,
        hmag, hgrad, hcoup, hpot⟩
      refine ⟨hvc, hwc, ?_, hnonneg, hφ0, ha0, hφinf, hainf, ?_, ?_, hcoup, hpot⟩
      · intro A B hA hAB
        obtain ⟨hφL, hgL, haL, hhL⟩ := hlocal A B hA hAB
        rw [hdv] at hgL
        rw [hdw] at hhL
        exact ⟨(hvac A B hA hAB).1, (hvac A B hA hAB).2, hφL, hgL, haL, hhL⟩
      · simpa only [hdw] using hmag
      · simpa only [hdv] using hgrad
    have hh := hmin (v.1.1, v.2.1) hVad
    dsimp only [radialEnergy] at hh
    rw [← hdv, ← hdw] at hh
    change (∫ r in Ioi (0 : ℝ),
      (n : ℝ) ^ 2 / (2 * r) * (deriv U.2 r) ^ 2 + r * (deriv U.1 r) ^ 2 +
      (n : ℝ) ^ 2 / r * (U.2 r) ^ 2 * (U.1 r) ^ 2 +
      (β : ℝ) / 2 * r * (1 - (U.1 r) ^ 2) ^ 2) ≤ _
    exact hh.trans_eq henergy.symm

end GiantVortex.RadialScalingOrdinary
end
