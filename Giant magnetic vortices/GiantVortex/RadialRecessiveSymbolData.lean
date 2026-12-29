module

public import GiantVortex.RadialFiniteWeberProfiles
public import GiantVortex.RadialTrueOverlapData
public import GiantVortex.RadialTrueOverlapValue
public import GiantVortex.RadialFiniteWeberSymbolCalculus
public import GiantVortex.RadialFiniteWeberComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Uniform symbol and scalar clearing-out data on the actual overlap. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

/-- Simultaneous actual-minimizer estimates used by recessive selection.
All constants precede the moving exponent, cutoff and minimizer. -/
theorem exists_recessive_symbol_data :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 1 ≤ K ∧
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
          L < T ∧ T < R ∧ ContDiffOn ℝ 2 p I ∧ ContDiffOn ℝ 2 Φ I ∧
            ∀ η ∈ I, 2 * η ≤ R ∧ 1 ≤ R - η ∧ 1 ≤ p η ∧
              η ≤ K * p η ∧ p η ≤ K * η ∧
              Φ η + |deriv Φ η| / (1 + η) ≤ K * Real.exp (-c * η ^ 2) := by
  intro J hJ hJord
  obtain ⟨Lb, hLb, Kb, hKb, hbase⟩ := RadialTrueOverlap.exists_uniform_moving_data J hJ hJord
  obtain ⟨βlo, hβlo, _, hβloJ⟩ := moving_data_coupling_lower J hJ
  let Jplus : Set (Ioi (0 : ℝ)) := Icc ⟨βlo, hβlo⟩ ⟨4, by norm_num⟩
  have hJplus : IsCompact Jplus := RadialCompactness.isCompact_positive_parameter_Icc _ _
  obtain ⟨Lc, _, c, hc, Cc, hCc, hcore⟩ := core_clearing_out Jplus hJplus ordConnected_Icc
  let L₀ := max Lb Lc
  let K := max (3 * Kb) Cc
  have hK1 : 1 ≤ K := (by linarith only [hKb] : 1 ≤ 3 * Kb).trans (le_max_left _ _)
  have hKbK : Kb ≤ K := (by linarith only [hKb] : Kb ≤ 3 * Kb).trans (le_max_left _ _)
  refine ⟨L₀, hLb.trans (le_max_left _ _), c, hc, K, hK1, ?_⟩
  intro α L hL
  obtain ⟨Nb, hNb, hdata⟩ := hbase α L ((le_max_left _ _).trans hL)
  obtain ⟨Nc, _, hclear⟩ := hcore α
  let N := max Nb Nc
  have hN : 2 ≤ N := hNb.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T := R ^ (α : ℝ)
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
  obtain ⟨hLT, hTR, _, hbhi, hraw⟩ := hdata β hβ n ((le_max_left _ _).trans hn) U hU hmin
  have hL1 : 1 ≤ L := hLb.trans ((le_max_left _ _).trans hL)
  have hn1 : 1 ≤ n := (by norm_num : 1 ≤ (2 : ℕ)).trans (hN.trans hn)
  obtain ⟨hΦ, hΓ⟩ := reflected_profiles_contDiffOn_closed_of_minimum hn1 hU hmin hTR
  have hcompare : ∀ η ∈ Icc L T, 0 < p η ∧ Γ η / 2 ≤ p η ∧ p η ≤ Γ η := by
    intro η hη
    exact symbol_comparison (hraw η hη).2.2.1 β.property.1.le β.property.2.le (hraw η hη).2.1
  have hpc : ContDiffOn ℝ 2 p (Icc L T) := positive_symbol_contDiffOn hΓ
    (fun η hη => (sub_pos.mpr (hη.2.trans_lt hTR)).ne')
    (fun η hη => Real.sqrt_pos.mp (hcompare η hη).1)
  refine ⟨hLT, hTR, hpc, hΦ, ?_⟩
  intro η hη
  obtain ⟨hhalf, hr, hΓ4, hscale, _, _, _, hΓerr, _⟩ := hraw η hη
  obtain ⟨hp, hΓp, hpΓ⟩ := hcompare η hη
  have hη1 : 1 ≤ η := hL1.trans hη.1
  let βpos : Ioi (0 : ℝ) := ⟨(β : ℝ), β.property.1⟩
  have hβplus : βpos ∈ Jplus := ⟨hβloJ β hβ, β.property.2.le⟩
  have hscalar := (hclear βpos hβplus n ((le_max_right _ _).trans hn) U hU hmin
    η ⟨(le_max_right _ _).trans (hL.trans hη.1), hη.2⟩).1
  refine ⟨hhalf, hr, by linarith only [hΓ4, hΓp], ?_, ?_, ?_⟩
  · exact hscale.trans ((mul_le_mul_of_nonneg_left hΓp (zero_le_one.trans hKb)).trans
      (mul_le_mul_of_nonneg_right hKbK hp.le))
  · exact (hpΓ.trans (RadialTrueOverlap.gamma_upper_bound (zero_le_one.trans hKb)
      hη1 hhalf hbhi hΓerr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hη1))
  · exact hscalar.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end GiantVortex.RadialFiniteWeber
end
