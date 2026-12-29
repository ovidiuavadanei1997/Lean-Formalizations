module

public import GiantVortex.RadialTrueOverlapData
public import GiantVortex.RadialTrueOverlapFirst
public import GiantVortex.RadialTrueOverlapSecond
public import GiantVortex.RadialTrueOverlapWindow
public import GiantVortex.RadialTrueOverlapIntegral
public import GiantVortex.RadialFiniteWeberWindow
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open Set MeasureTheory
namespace GiantVortex.Internal

theorem true_overlap_estimates_v1 :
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
          let b : ℝ := 2 * (n : ℝ) / R ^ 2
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let p : ℝ → ℝ := fun η =>
            Real.sqrt ((Γ η) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
          (∀ η ∈ I,
            |p η - (b * η - (β : ℝ) / (2 * b * η))| ≤
              C * (1 / η ^ 3 + η ^ 2 / R) ∧
            |derivWithin p I η - (b + (β : ℝ) / (2 * b * η ^ 2))| ≤
              C * (1 / η ^ 4 + η / R) ∧
            |derivWithin (derivWithin p I) I η + (β : ℝ) / (b * η ^ 3)| ≤
              C * (1 / η ^ 5 + 1 / R)) ∧
          (∫ η in L..T,
            |derivWithin (derivWithin p I) I η| / (p η) ^ 2 +
              |derivWithin p I η| ^ 2 / (p η) ^ 3 +
              (β : ℝ) * (Φ η) ^ 2 / p η) ≤ C / L ^ 2 := by
  intro J hJ hJord
  obtain ⟨L₀, hL₀, K, hK, hdata⟩ := RadialTrueOverlap.exists_uniform_moving_data J hJ hJord
  obtain ⟨A, hA, hvaluefirst⟩ := RadialTrueOverlap.exists_sharp_value_first_bound K hK
  obtain ⟨B, hB, hsecond⟩ := RadialTrueOverlap.exists_sharp_second_bound K A hK hA.le
  let D : ℝ := 4 * K * K + (2 * K + 1) ^ 2 * K ^ 3 + (6 * K + 5 * K ^ 3 + 2 * K ^ 2) * K ^ 2
  let C : ℝ := A + B + D + 1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; linarith only [hA, hB, hD]
  have hAC : A ≤ C := by dsimp only [C]; linarith only [hB, hD]
  have hBC : B ≤ C := by dsimp only [C]; linarith only [hA, hD]
  have hDC : D / 2 ≤ C := by dsimp only [C]; linarith only [hA, hB, hD]
  refine ⟨L₀, zero_lt_one.trans_le hL₀, C, hC, ?_⟩
  intro α L hL
  obtain ⟨N, hN, hactual⟩ := hdata α L hL
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T : ℝ := R ^ (α : ℝ)
  let I := Icc L T
  let b : ℝ := 2 * (n : ℝ) / R ^ 2
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
  change L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧ (∀ η ∈ I, |p η - (b * η - (β : ℝ) / (2 * b * η))| ≤ C * (1 / η ^ 3 + η ^ 2 / R) ∧ |derivWithin p I η - (b + (β : ℝ) / (2 * b * η ^ 2))| ≤ C * (1 / η ^ 4 + η / R) ∧ |derivWithin (derivWithin p I) I η + (β : ℝ) / (b * η ^ 3)| ≤ C * (1 / η ^ 5 + 1 / R)) ∧ (∫ η in L..T, |derivWithin (derivWithin p I) I η| / (p η) ^ 2 + |derivWithin p I η| ^ 2 / (p η) ^ 3 + (β : ℝ) * (Φ η) ^ 2 / p η) ≤ C / L ^ 2
  obtain ⟨hLT, hTR, hblo, hbhi, hraw⟩ := hactual β hβ n hn U hU hmin
  have hn1 : 1 ≤ n := (by norm_num : 1 ≤ (2 : ℕ)).trans (hN.trans hn)
  have hsmooth := RadialFiniteWeber.reflected_profiles_smooth_of_minimum hn1 hU hmin R
  have hΦ : ContDiffOn ℝ 2 Φ I := (hsmooth.1.mono (fun η hη => hη.2.trans_lt hTR)).of_le (by norm_num)
  have hΓ : ContDiffOn ℝ 2 Γ (Iio R) := hsmooth.2.of_le (by norm_num)
  have hcoarse : ∀ η ∈ I, 1 ≤ R - η ∧ 4 ≤ Γ η ∧ η ≤ K * (Γ η / 2) ∧ |deriv Γ η| ≤ K ∧ η * |deriv (deriv Γ) η| ≤ K ∧ η ^ 2 * (Φ η) ^ 2 ≤ K := fun η hη => let d := hraw η hη; ⟨d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1⟩
  have hwindow := RadialFiniteWeber.positive_symbol_window (hL₀.trans hL) hLT hTR hK β.property.1.le β.property.2.le hΦ hΓ hcoarse
  have hrelations := RadialTrueOverlap.positive_symbol_ordinary_relations hLT hTR hΓ hwindow.1
  have hpjets : ∀ η ∈ I, derivWithin p I η = deriv p η ∧ derivWithin (derivWithin p I) I η = deriv (deriv p) η := hrelations.1
  refine ⟨hLT, hTR, hwindow.1, ?_, ?_⟩
  intro η hη
  obtain ⟨hhalf, hr, hG, hscale0, hG1, _hG2weighted, _hΦweighted, hGsharp, hG1sharp, hG2sharp⟩ := hraw η hη
  have hη1 : 1 ≤ η := hL₀.trans (hL.trans hη.1)
  have hη0 : 0 < η := zero_lt_one.trans_le hη1
  have hR0 : 0 < R := (mul_pos (by norm_num : (0 : ℝ) < 2) hη0).trans_le hhalf
  have hcompare := RadialFiniteWeber.symbol_comparison hG β.property.1.le β.property.2.le hr
  obtain ⟨hp1, hG0, hGp, hscale⟩ := RadialFiniteWeber.symbol_scale_transfer hG hcompare.2.1 hK0 hscale0
  have hident := hrelations.2 η hη
  have hupper := RadialTrueOverlap.value_numeric hK hη1 hhalf hblo hbhi β.property.1.le β.property.2.le hcompare.1 hcompare.2.2 hscale hident.1 hGsharp
  have hfirst := hvaluefirst η R b (β : ℝ) (p η) (Γ η) (deriv Γ η) (deriv p η) hη1 hhalf hblo hbhi β.property.1.le β.property.2.le hcompare.1 hcompare.2.2 hscale hG1 hident.1 hident.2.1 hGsharp hG1sharp
  have hsecondpoint := hsecond η R b (β : ℝ) (p η) (Γ η) (deriv Γ η) (deriv (deriv Γ) η) (deriv (deriv p) η) hη1 hhalf β.property.1.le β.property.2.le hblo hbhi hp1 hupper.1 hscale hG0 hGp hG1 hG1sharp hG2sharp hfirst.1 hident.2.2
  refine ⟨hfirst.1.trans (mul_le_mul_of_nonneg_right hAC (by positivity)), ?_, ?_⟩
  rw [(hpjets η hη).1]
  exact hfirst.2.trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  rw [(hpjets η hη).2]
  exact hsecondpoint.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
  have hint : (∫ η in L..T, |derivWithin (derivWithin p I) I η| / (p η) ^ 2 + |derivWithin p I η| ^ 2 / (p η) ^ 3 + (β : ℝ) * (Φ η) ^ 2 / p η) ≤ D / (2 * L ^ 2) := (RadialTrueOverlap.three_term_integral_reorder (p := p) (d := derivWithin p I) (dd := derivWithin (derivWithin p I) I) (Φ := Φ) (β := (β : ℝ)) (L := L) (T := T)).le.trans hwindow.2.2.2.1
  exact hint.trans (by simpa only [div_div] using div_le_div_of_nonneg_right hDC (sq_nonneg L))

end GiantVortex.Internal
end
