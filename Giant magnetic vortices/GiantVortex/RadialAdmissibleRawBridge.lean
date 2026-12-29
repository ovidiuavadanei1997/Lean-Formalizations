module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
public import GiantVortex.RadialRawContinuousCompetitorTransfer

/-! Exact identification with the previously verified full raw competitor class. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

/-- On the continuous presentation, the literal admissible class is exactly
the original raw class with actual derivatives. The continuity conditions
cannot be discarded for arbitrary pointwise raw representatives. -/
theorem admissible_iff_continuous_raw (n : ℕ) (β : ℝ) :
  let S : Set (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) :=
    {q |
      (∀ A B : ℝ, 0 < A → A ≤ B →
        MemLp q.1.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.1.2 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.2 2 (volume.restrict (Icc A B))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, q.1.1 r * deriv ψ r) = -(∫ r : ℝ, q.1.2 r * ψ r) ∧
        (∫ r : ℝ, q.2.1 r * deriv ψ r) = -(∫ r : ℝ, q.2.2 r * ψ r)) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ q.1.1 r ∧ 0 ≤ q.2.1 r) ∧
      Tendsto q.1.1 (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto q.2.1 (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto q.1.1 atTop (𝓝 1) ∧ Tendsto q.2.1 atTop (𝓝 0) ∧
      IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r * (q.1.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => β / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) (Ioi 0)}
  ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U ↔
    ContinuousOn U.1 (Ioi 0) ∧ ContinuousOn U.2 (Ioi 0) ∧
      ((U.1, deriv U.1), (U.2, deriv U.2)) ∈ S := by
  dsimp only
  refine fun U => ⟨?_, ?_⟩
  · rintro ⟨hcφ, hca, hlocal, hrest⟩
    refine ⟨hcφ, hca, (fun A B hA hAB => (hlocal A B hA hAB).2.2), ?_, hrest⟩
    exact fun ψ hψ hc hs => ⟨
      RadialFirstVariationOrdinary.local_ac_weak_test_positive
        (fun A B hA hAB => (hlocal A B hA hAB).1) hψ hc hs,
      RadialFirstVariationOrdinary.local_ac_weak_test_positive
        (fun A B hA hAB => (hlocal A B hA hAB).2.1) hψ hc hs⟩
  · rintro ⟨hcφ, hca, hLp, hWeak, hrest⟩
    refine ⟨hcφ, hca, ?_, hrest⟩
    exact fun A B hA hAB => ⟨
      ((RadialRepresentativeOrdinary.continuous_local_weak_h1_iff hcφ).mp
        ⟨deriv U.1, (fun a b ha hab => (hLp a b ha hab).1),
          (fun a b ha hab => (hLp a b ha hab).2.1),
          (fun ψ hψ hc hs => (hWeak ψ hψ hc hs).1)⟩).1 A B hA hAB,
      ((RadialRepresentativeOrdinary.continuous_local_weak_h1_iff hca).mp
        ⟨deriv U.2, (fun a b ha hab => (hLp a b ha hab).2.2.1),
          (fun a b ha hab => (hLp a b ha hab).2.2.2),
          (fun ψ hψ hc hs => (hWeak ψ hψ hc hs).2)⟩).1 A B hA hAB,
      hLp A B hA hAB⟩

/-- Minimizing over the continuous presentation is equivalent to minimizing over
every raw weak-H¹ competitor; the representative producer is consumed. -/
theorem energy_lower_bound_iff_full_raw (n : ℕ) (β : ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ)) :
  let S : Set (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) :=
    {q |
      (∀ A B : ℝ, 0 < A → A ≤ B →
        MemLp q.1.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.1.2 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.2 2 (volume.restrict (Icc A B))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, q.1.1 r * deriv ψ r) = -(∫ r : ℝ, q.1.2 r * ψ r) ∧
        (∫ r : ℝ, q.2.1 r * deriv ψ r) = -(∫ r : ℝ, q.2.2 r * ψ r)) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ q.1.1 r ∧ 0 ≤ q.2.1 r) ∧
      Tendsto q.1.1 (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto q.2.1 (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto q.1.1 atTop (𝓝 1) ∧ Tendsto q.2.1 atTop (𝓝 0) ∧
      IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r * (q.1.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => β / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) (Ioi 0)}
  let E : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) → ℝ :=
    fun q => ∫ r in Ioi (0 : ℝ),
      (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2 + r * (q.1.2 r) ^ 2 +
      (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2 +
      β / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2
  (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) ↔
    ∀ q ∈ S, E ((U.1, deriv U.1), (U.2, deriv U.2)) ≤ E q := by
  dsimp only
  refine ⟨?_, fun h V hV => h _ ((admissible_iff_continuous_raw n β V).mp hV).2.2⟩
  refine fun h => (RadialRepresentativeOrdinary.energy_lower_bound_iff_continuous_derivative_competitors
    (n : ℝ) β ((U.1, deriv U.1), (U.2, deriv U.2))).mpr ?_
  rintro q ⟨hq, hcφ, hca, _hAC, hdφ, hda⟩
  have he : ((q.1.1, deriv q.1.1), (q.2.1, deriv q.2.1)) = q :=
    Prod.ext (Prod.ext rfl hdφ.symm) (Prod.ext rfl hda.symm)
  have hb := h (q.1.1, q.2.1)
    ((admissible_iff_continuous_raw n β (q.1.1, q.2.1)).mpr ⟨hcφ, hca, he.symm ▸ hq⟩)
  simpa only [radialEnergy, ← hdφ, ← hda] using hb

end GiantVortex.RadialVariation
end
