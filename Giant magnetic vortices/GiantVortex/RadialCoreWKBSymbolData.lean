module

public import GiantVortex.Frozen.TrueOverlapEstimatesV1
public import GiantVortex.RadialRecessiveSymbolData
public import GiantVortex.CoreWKBCoarseSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Actual-minimizer symbol data for the core Weber reduction, obtained from
the certified true-overlap estimate and the established moving-profile bounds. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

theorem exists_core_weber_symbol_data :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let I := Icc L T
          let b := 2 * (n : ℝ) / R ^ 2
          let Γ : ℝ → ℝ := fun x => (n : ℝ) / (R - x) * U.2 (R - x)
          let p : ℝ → ℝ := fun x => Real.sqrt (Γ x ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2))
          L < T ∧ T < R ∧ 0 < b ∧ 1 ≤ K * b ∧ b ≤ K ∧ ContDiffOn ℝ 2 p I ∧
          ∀ x ∈ I, 2 * x ≤ R ∧ 1 ≤ p x ∧ x ≤ K * p x ∧
            |p x - (b * x - (β : ℝ) / (2 * b * x))| ≤ K * (1 / x ^ 3 + x ^ 2 / R) ∧
            |p x - b * x| ≤ K * (1 / x + x ^ 2 / R) ∧ |derivWithin p I x| ≤ K := by
  intro J hJ hJord
  obtain ⟨Lr, hLr, Kr, hKr, hraw⟩ := RadialTrueOverlap.exists_uniform_moving_data J hJ hJord
  obtain ⟨Ls, hLs, _c, _hc, Ks, hKs, hsym⟩ := exists_recessive_symbol_data J hJ hJord
  obtain ⟨Le, _hLe, C, hC, hex⟩ := true_overlap_estimates J hJ hJord
  let L₀ := max (max Lr Ls) Le
  let K := 3 * Kr + 3 * C + Ks + 1
  have hKr0 := zero_le_one.trans hKr
  have hKs0 := zero_le_one.trans hKs
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hKr0, hKs0, hC]
  have hKrK : Kr ≤ K := by dsimp only [K]; linarith only [hKr0, hKs0, hC]
  have hKsK : Ks ≤ K := by dsimp only [K]; linarith only [hKr0, hC]
  have hCK : C ≤ K := by dsimp only [K]; linarith only [hKr0, hKs0, hC]
  have hroughK : C + 2 * Kr ≤ K := by dsimp only [K]; linarith only [hKr0, hKs0, hC]
  have hderivK : 3 * Kr + 2 * C ≤ K := by dsimp only [K]; linarith only [hKs0, hC]
  refine ⟨L₀, hLr.trans ((le_max_left _ _).trans (le_max_left _ _)), K, hK, ?_⟩
  intro α L hL
  have hLrL : Lr ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLsL : Ls ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLeL : Le ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Nr, hNr, hr⟩ := hraw α L hLrL
  obtain ⟨Ns, _hNs, hs⟩ := hsym α L hLsL
  obtain ⟨Ne, _hNe, he⟩ := hex α L hLeL
  let N := max Nr (max Ns Ne)
  have hN : 2 ≤ N := hNr.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  have hnr : Nr ≤ n := (le_max_left _ _).trans hn
  have hns : Ns ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hne : Ne ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T := R ^ (α : ℝ)
  let I := Icc L T
  let b := 2 * (n : ℝ) / R ^ 2
  let Γ : ℝ → ℝ := fun x => (n : ℝ) / (R - x) * U.2 (R - x)
  let p : ℝ → ℝ := fun x => Real.sqrt (Γ x ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2))
  obtain ⟨_, _, hblo, hbhi, _⟩ := hr β hβ n hnr U hU hmin
  obtain ⟨hLT, hTR, hpc, _, hsp⟩ := hs β hβ n hns U hU hmin
  obtain ⟨_, _, _, hsharp, _⟩ := he β hβ n hne U hU hmin
  have hb : 0 < b := RadialTrueOverlap.positive_slope (zero_lt_one.trans_le hKr) hblo
  refine ⟨hLT, hTR, hb, hblo.trans (mul_le_mul_of_nonneg_right hKrK hb.le),
    hbhi.trans hKrK, hpc, ?_⟩
  intro x hx
  obtain ⟨hhalf, _, hp1, hscale, _, _⟩ := hsp x hx
  obtain ⟨hval, hjet, _⟩ := hsharp x hx
  have hx1 : 1 ≤ x := hLr.trans (hLrL.trans hx.1)
  have hx0 := zero_lt_one.trans_le hx1
  have hR0 : 0 < R := by linarith only [hx0, hhalf]
  have hcoarse := CoreWKB.coarse_symbol_errors hKr hC.le hx1 hhalf hb hblo hbhi
    β.property.1.le β.property.2.le hval hjet
  refine ⟨hhalf, hp1, hscale.trans (mul_le_mul_of_nonneg_right hKsK (zero_le_one.trans hp1)),
    hval.trans (mul_le_mul_of_nonneg_right hCK (by positivity)),
    hcoarse.1.trans (mul_le_mul_of_nonneg_right hroughK (by positivity)), hcoarse.2.trans hderivK⟩

end GiantVortex.RadialFiniteWeber
end
