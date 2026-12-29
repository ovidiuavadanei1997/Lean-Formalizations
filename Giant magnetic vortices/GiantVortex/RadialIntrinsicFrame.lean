module

public import GiantVortex.Frozen.FiniteWeberFrameV1
public import GiantVortex.FiniteWeberFrameUniqueness
public import GiantVortex.RadialFiniteWeberSymbolCalculus
public import GiantVortex.RadialFiniteWeberProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Transfer of the certified finite-frame estimates to its intrinsic data. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

/-- Every frame satisfying the printed equation and endpoint normalization
inherits the certified WKB estimates on the physical interval. -/
theorem exists_intrinsic_frame_bounds :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let I := Icc L T
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
          let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
          let G : ℝ → ℝ := fun η => (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
          ∀ d g : ℝ → ℝ, ContDiffOn ℝ 2 d I → ContDiffOn ℝ 2 g I →
          (∀ η ∈ I,
            derivWithin (derivWithin d I) I η = (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * d η ∧
            derivWithin (derivWithin g I) I η = (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * g η) →
          (d T = D T ∧ derivWithin d I T = derivWithin D I T ∧
            derivWithin g I L * G L = g L * derivWithin G I L ∧
            d L * derivWithin g I L - derivWithin d I L * g L = 1) →
          L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
          ∃ e_d e_g : ℝ → ℝ, ContDiffOn ℝ 1 e_d I ∧ ContDiffOn ℝ 1 e_g I ∧
            ∀ η ∈ I,
              d η * derivWithin g I η - derivWithin d I η * g η = 1 ∧
              0 < d η ∧ 0 < g η ∧ d η = D η * (1 + e_d η) ∧
              g η = G η * (1 + e_g η) ∧
              |e_d η| + |e_g η| + |derivWithin e_d I η| / p η +
                |derivWithin e_g I η| / p η +
                |derivWithin d I η / (p η * D η) + 1| +
                |derivWithin g I η / (p η * G η) - 1| ≤ C / L ^ 2 := by
  intro J hJ hJord
  obtain ⟨L₀, hL₀, C, hC, hframe⟩ := finite_weber_frame J hJ hJord
  refine ⟨L₀, hL₀, C, hC, ?_⟩
  intro α L hL
  obtain ⟨N, hN, hframe⟩ := hframe α L hL
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T := R ^ (α : ℝ)
  let I := Icc L T
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
  let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
  let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
  let G : ℝ → ℝ := fun η => (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
  dsimp only
  intro d g hd hg hODE hnorm
  obtain ⟨hLT, hTR, hp, d₀, g₀, ed, eg, hd₀, hg₀, hed, heg, hbounds, hterminal, hjterminal, hRobin, _⟩ :=
    hframe β hβ n hn U hU hmin
  have hleft : L ∈ I := ⟨le_rfl, hLT.le⟩
  have hn1 : 1 ≤ n := (by norm_num : 1 ≤ (2 : ℕ)).trans (hN.trans hn)
  obtain ⟨hΦ, hΓ⟩ := reflected_profiles_contDiffOn_closed_of_minimum hn1 hU hmin hTR
  have hpc : ContDiffOn ℝ 2 p I := positive_symbol_contDiffOn hΓ
    (fun η hη => (sub_pos.mpr (hη.2.trans_lt hTR)).ne') (fun η hη => Real.sqrt_pos.mp (hp η hη))
  have hV : ContinuousOn (fun η => p η ^ 2 + (β : ℝ) * Φ η ^ 2) I :=
    (hpc.continuousOn.pow 2).add (continuousOn_const.mul (hΦ.continuousOn.pow 2))
  have hG : G L ≠ 0 := by
    have hroot : 0 < Real.sqrt (p L) := Real.sqrt_pos.mpr (hp L hleft)
    dsimp only [G]
    positivity
  obtain ⟨hdd, hgg⟩ := FiniteWeberBasis.eqOn_of_normalized_frames hLT
    (fun η => p η ^ 2 + (β : ℝ) * Φ η ^ 2) d₀ g₀ d g hV hd₀ hg₀ hd hg
    (fun η hη => (hbounds η hη).1) (fun η hη => (hbounds η hη).2.1)
    (fun η hη => (hODE η hη).1) (fun η hη => (hODE η hη).2)
    (hbounds L hleft).2.2.1 hnorm.2.2.2
    (hnorm.1.trans hterminal.symm) (hnorm.2.1.trans hjterminal.symm)
    hG hRobin hnorm.2.2.1
  refine ⟨hLT, hTR, hp, ed, eg, hed, heg, ?_⟩
  intro η hη
  have hdj := derivWithin_congr hdd (hdd hη)
  have hgj := derivWithin_congr hgg (hgg hη)
  simpa only [hdd hη, hgg hη, hdj, hgj] using (hbounds η hη).2.2

end GiantVortex.RadialFiniteWeber
end
