module

public import GiantVortex.RadialFiniteWeberUniformSymbol
public import GiantVortex.WithinJetRestriction

/-! The actual finite defect has the manuscript's localized tail bound.
Restricting the source window preserves both within jets of the same symbol. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

theorem exists_uniform_localized_defect_tail :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L → ∀ M : ℝ, L ≤ M →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      let T := R ^ (α : ℝ)
      let I := Icc L T
      let Φ : ℝ → ℝ := fun η => U.1 (R - η)
      let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
      let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
      M < T ∧ T < R ∧ ContDiffOn ℝ 2 p I ∧ ContDiffOn ℝ 2 Φ I ∧
        (∀ η ∈ I, 0 < p η) ∧
        (∫ η in M..T,
          |(β : ℝ) * Φ η ^ 2 - (3 / 4 : ℝ) * (derivWithin p I η) ^ 2 / p η ^ 2 +
            (1 / 2 : ℝ) * derivWithin (derivWithin p I) I η / p η| / p η) ≤ C / M ^ 2 := by
  intro J hJ hJord
  obtain ⟨L₀, hL₀, C, hC, hbounds⟩ := exists_uniform_symbol_error_bounds J hJ hJord
  refine ⟨L₀, hL₀, C, hC, fun α L hL M hLM => ?_⟩
  obtain ⟨N₁, hN₁, hbase⟩ := hbounds α L hL
  obtain ⟨N₂, _hN₂, htail⟩ := hbounds α M (hL.trans hLM)
  let N := max N₁ N₂
  have hN : 2 ≤ N := hN₁.trans (le_max_left _ _)
  refine ⟨N, hN, fun β hβ n hn U hU hmin => ?_⟩
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T := R ^ (α : ℝ)
  let p : ℝ → ℝ := fun η => Real.sqrt
    (((n : ℝ) / (R - η) * U.2 (R - η)) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
  obtain ⟨hLT, hTR, hpos, hp, hPhi, _hfirst, _hmass⟩ :=
    hbase β hβ n ((le_max_left _ _).trans hn) U hU hmin
  obtain ⟨hMT, _hTR, _hpos, _hp, _hPhi, _hfirst, hmass⟩ :=
    htail β hβ n ((le_max_right _ _).trans hn) U hU hmin
  change L < T at hLT
  change M < T at hMT
  change ContDiffOn ℝ 2 p (Icc L T) at hp
  refine ⟨hMT, hTR, hp, hPhi, hpos, ?_⟩
  have heq : (∫ η in M..T,
      |(β : ℝ) * U.1 (R - η) ^ 2 - (3 / 4 : ℝ) * (derivWithin p (Icc L T) η) ^ 2 / p η ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc L T)) (Icc L T) η / p η| / p η) =
      ∫ η in M..T,
      |(β : ℝ) * U.1 (R - η) ^ 2 - (3 / 4 : ℝ) * (derivWithin p (Icc M T) η) ^ 2 / p η ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc M T)) (Icc M T) η / p η| / p η := by
    apply intervalIntegral.integral_congr
    intro η hη
    dsimp only
    have hx : η ∈ Icc M T := by simpa only [uIcc_of_le hMT.le] using hη
    have hj := WithinJetRestriction.first_second_jets_restrict (f := p)
      (Icc_subset_Icc hLM le_rfl) (uniqueDiffOn_Icc hMT) (uniqueDiffOn_Icc hLT) hp hx
    rw [← hj.1, ← hj.2]
  exact heq.le.trans hmass

end GiantVortex.RadialFiniteWeber
end
