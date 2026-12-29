module

public import GiantVortex.RadialFiniteWeberMovingData
public import GiantVortex.RadialFiniteWeberWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform positive-symbol/error production from full actual radial minimizers. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

theorem exists_uniform_symbol_error_bounds :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      let T := R ^ (α : ℝ)
      let I := Icc L T
      let Φ : ℝ → ℝ := fun η => U.1 (R - η)
      let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
      let p : ℝ → ℝ := fun η => Real.sqrt ((Γ η) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
      L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
      ContDiffOn ℝ 2 p I ∧ ContDiffOn ℝ 2 Φ I ∧
      (∀ η ∈ I, |derivWithin p I η| / (p η) ^ 2 ≤ C / L ^ 2) ∧
      (∫ η in L..T,
        |(β : ℝ) * (Φ η) ^ 2 - (3 / 4 : ℝ) * (derivWithin p I η) ^ 2 / (p η) ^ 2 +
          (1 / 2 : ℝ) * derivWithin (derivWithin p I) I η / p η| / p η) ≤ C / L ^ 2 := by
  intro J hJ hJord
  obtain ⟨L₀, hL₀, K, hK, hdata⟩ := exists_uniform_moving_data J hJ hJord
  let B : ℝ := (2 * K + 1) * K ^ 2
  let D : ℝ := 4 * K * K + (2 * K + 1) ^ 2 * K ^ 3 + (6 * K + 5 * K ^ 3 + 2 * K ^ 2) * K ^ 2
  let C : ℝ := B + D + 1
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; linarith only [hB, hD]
  have hBC : B ≤ C := by dsimp only [C]; linarith only [hD]
  have hDC : D / 2 ≤ C := by dsimp only [C]; linarith only [hB, hD]
  refine ⟨L₀, zero_lt_one.trans_le hL₀, C, hC, ?_⟩
  intro α L hL
  obtain ⟨N, hN, hactual⟩ := hdata α L hL
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  obtain ⟨hLT, hTR, hraw⟩ := hactual β hβ n hn U hU hmin
  have hn₁ : 1 ≤ n := (by norm_num : 1 ≤ (2 : ℕ)).trans (hN.trans hn)
  have hsmooth := reflected_profiles_smooth_of_minimum hn₁ hU hmin R
  have hΦ : ContDiffOn ℝ 2 (fun η : ℝ => U.1 (R - η)) (Icc L (R ^ (α : ℝ))) := (hsmooth.1.mono (fun η hη => hη.2.trans_lt hTR)).of_le (by norm_num)
  have hΓ : ContDiffOn ℝ 2 (fun η : ℝ => (n : ℝ) / (R - η) * U.2 (R - η)) (Iio R) := hsmooth.2.of_le (by norm_num)
  have hwindow := positive_symbol_window (hL₀.trans hL) hLT hTR hK β.property.1.le β.property.2.le hΦ hΓ hraw
  have hBCdiv : B / L ^ 2 ≤ C / L ^ 2 := div_le_div_of_nonneg_right hBC (sq_nonneg L)
  have hDCdiv : D / (2 * L ^ 2) ≤ C / L ^ 2 := by simpa only [div_div] using div_le_div_of_nonneg_right hDC (sq_nonneg L)
  refine ⟨hLT, hTR, hwindow.1, hwindow.2.1, hΦ, ?_, ?_⟩
  · exact fun η hη => (hwindow.2.2.1 η hη).trans hBCdiv
  exact hwindow.2.2.2.2.trans hDCdiv

end GiantVortex.RadialFiniteWeber
end
