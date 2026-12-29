module

public import GiantVortex.RadialProfileRepresentativeNormalization
public import GiantVortex.RadialEnergyRepresentativeCongruence

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace GiantVortex.RadialRepresentativeOrdinary

/-- Produce a continuous derivative presentation in the same complete raw
admissible class, preserving all four fields AE and the exact energy. -/
theorem raw_admissible_continuous_derivative_representative (n β : ℝ) :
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
      IntegrableOn (fun r : ℝ => n ^ 2 / (2 * r) * (q.2.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r * (q.1.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => n ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => β / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) (Ioi 0)}
  let E : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) → ℝ :=
    fun q => ∫ r in Ioi (0 : ℝ),
      n ^ 2 / (2 * r) * (q.2.2 r) ^ 2 + r * (q.1.2 r) ^ 2 +
      n ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2 +
      β / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2
  ∀ q ∈ S, ∃ v ∈ S,
    ContinuousOn v.1.1 (Ioi 0) ∧ ContinuousOn v.2.1 (Ioi 0) ∧
    (∀ A B : ℝ, 0 < A → A ≤ B →
      AbsolutelyContinuousOnInterval v.1.1 A B ∧
      AbsolutelyContinuousOnInterval v.2.1 A B) ∧
    v.1.2 = deriv v.1.1 ∧ v.2.2 = deriv v.2.1 ∧
    q.1.1 =ᵐ[volume.restrict (Ioi 0)] v.1.1 ∧
    q.1.2 =ᵐ[volume.restrict (Ioi 0)] v.1.2 ∧
    q.2.1 =ᵐ[volume.restrict (Ioi 0)] v.2.1 ∧
    q.2.2 =ᵐ[volume.restrict (Ioi 0)] v.2.2 ∧ E q = E v ∧
    (∫ r in Ioi (0 : ℝ), n ^ 2 / (2 * r) * (q.2.2 r) ^ 2) =
      ∫ r in Ioi (0 : ℝ), n ^ 2 / (2 * r) * (v.2.2 r) ^ 2 := by
  dsimp only
  intro q hq
  rcases hq with ⟨hLp, hWeak, hNonneg, hφ₀, ha₀, hφInf, haInf,
    hMagnetic, hGradient, hCoupling, hPotential⟩
  obtain ⟨v, hvEq, hvAC, hvC, hvD, hvLp, hvDLp, hvWeak, hvNonneg, hv₀, hvInf⟩ :=
    raw_profile_continuous_derivative_representative
      (fun A B hA hAB => (hLp A B hA hAB).1)
      (fun A B hA hAB => (hLp A B hA hAB).2.1)
      (fun ψ hψ hc hs => (hWeak ψ hψ hc hs).1)
      (fun r hr => (hNonneg r hr).1) hφ₀ hφInf
  obtain ⟨w, hwEq, hwAC, hwC, hwD, hwLp, hwDLp, hwWeak, hwNonneg, hw₀, hwInf⟩ :=
    raw_profile_continuous_derivative_representative
      (fun A B hA hAB => (hLp A B hA hAB).2.2.1)
      (fun A B hA hAB => (hLp A B hA hAB).2.2.2)
      (fun ψ hψ hc hs => (hWeak ψ hψ hc hs).2)
      (fun r hr => (hNonneg r hr).2) ha₀ haInf
  have hfields := radial_four_energy_densities_ae n β hvEq hvD.symm hwEq hwD.symm
  refine ⟨((v, deriv v), (w, deriv w)), ?_, hvC, hwC, ?_, rfl, rfl,
    hvEq, hvD.symm, hwEq, hwD.symm, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hv₀, hw₀, hvInf, hwInf,
      (integrable_congr hfields.1).mp hMagnetic,
      (integrable_congr hfields.2.1).mp hGradient,
      (integrable_congr hfields.2.2.1).mp hCoupling,
      (integrable_congr hfields.2.2.2.1).mp hPotential⟩
    · intro A B hA hAB
      exact ⟨hvLp A B hA hAB, hvDLp A B hA hAB,
        hwLp A B hA hAB, hwDLp A B hA hAB⟩
    · intro ψ hψ hc hs
      exact ⟨hvWeak ψ hψ hc hs, hwWeak ψ hψ hc hs⟩
    · intro r hr
      exact ⟨hvNonneg r hr, hwNonneg r hr⟩
  · intro A B hA hAB
    exact ⟨hvAC A B hA hAB, hwAC A B hA hAB⟩
  · exact integral_congr_ae hfields.2.2.2.2
  · exact integral_congr_ae hfields.1

/-- The full raw competitor class and its continuous actual-derivative
presentations give the same energy lower-bound condition, hence the same
minimum problem. The representative producer is consumed in the proof. -/
theorem energy_lower_bound_iff_continuous_derivative_competitors (n β : ℝ) :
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
      IntegrableOn (fun r : ℝ => n ^ 2 / (2 * r) * (q.2.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r * (q.1.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => n ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => β / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) (Ioi 0)}
  let E : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) → ℝ :=
    fun q => ∫ r in Ioi (0 : ℝ),
      n ^ 2 / (2 * r) * (q.2.2 r) ^ 2 + r * (q.1.2 r) ^ 2 +
      n ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2 +
      β / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2
  let C : Set (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) :=
    {q | q ∈ S ∧ ContinuousOn q.1.1 (Ioi 0) ∧ ContinuousOn q.2.1 (Ioi 0) ∧
      (∀ A B : ℝ, 0 < A → A ≤ B →
        AbsolutelyContinuousOnInterval q.1.1 A B ∧
        AbsolutelyContinuousOnInterval q.2.1 A B) ∧
      q.1.2 = deriv q.1.1 ∧ q.2.2 = deriv q.2.1}
  ∀ q, (∀ p ∈ S, E q ≤ E p) ↔ (∀ p ∈ C, E q ≤ E p) := by
  dsimp only
  intro q
  constructor
  · intro h p hp
    exact h p hp.1
  · intro h p hp
    obtain ⟨v, hvS, hvCφ, hvCa, hvAC, hvDφ, hvDa, _, _, _, _, hEnergy, _⟩ :=
      raw_admissible_continuous_derivative_representative n β p hp
    have hbound := h v ⟨hvS, hvCφ, hvCa, hvAC, hvDφ, hvDa⟩
    calc
      _ ≤ _ := hbound
      _ = _ := hEnergy.symm

end GiantVortex.RadialRepresentativeOrdinary

end
