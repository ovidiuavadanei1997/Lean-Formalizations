/- Copyright (c) 2026. All rights reserved. -/
module

public import GiantVortex.RadialFiniteWeberMovingData
public import GiantVortex.RadialTrueOverlapGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp moving-profile data for the same arbitrary full radial minimizer. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialTrueOverlap
/-- Uniform coarse and sharp moving-profile data; both constants precede the
window exponent and lower cutoff, and all estimates use the same minimizer. -/
theorem exists_uniform_moving_data :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let b := 2 * (n : ℝ) / R ^ 2
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          L < T ∧ T < R ∧ 1 ≤ K * b ∧ b ≤ K ∧ ∀ η ∈ Icc L T,
            2 * η ≤ R ∧ 1 ≤ R - η ∧ 4 ≤ Γ η ∧ η ≤ K * (Γ η / 2) ∧
            |deriv Γ η| ≤ K ∧ η * |deriv (deriv Γ) η| ≤ K ∧
            η ^ 2 * (Φ η) ^ 2 ≤ K ∧
            |Γ η - b * η| ≤ K * (1 / η ^ 3 + η ^ 2 / R) ∧
            |deriv Γ η - b| ≤ K * (1 / η ^ 4 + η / R) ∧
            |deriv (deriv Γ) η| ≤ K * (1 / η ^ 5 + 1 / R) := by
  intro J hJ hJord
  obtain ⟨Lb, hLb, Kb, hKb, hbase⟩ := RadialFiniteWeber.exists_uniform_moving_data J hJ hJord
  obtain ⟨βlo, hβlo, hβlo1, hβloJ⟩ := RadialFiniteWeber.moving_data_coupling_lower J hJ
  let Jplus : Set (Ioi (0 : ℝ)) := Icc ⟨βlo, hβlo⟩ ⟨4, by norm_num⟩
  have hJplus : IsCompact Jplus := RadialCompactness.isCompact_positive_parameter_Icc _ _
  have hJplusOrd : OrdConnected Jplus := ordConnected_Icc
  obtain ⟨Lc, _hLc, c, hc, C, hC, hcore⟩ := core_clearing_out Jplus hJplus hJplusOrd
  let m : ℝ := Real.sqrt βlo / 2
  have hm : 0 < m := half_pos (Real.sqrt_pos.mpr hβlo)
  obtain ⟨Nc, _hNc, hcoarse⟩ := coarse_radius_localization Jplus hJplus hJplusOrd m hm
  obtain ⟨A, hA, hgauss⟩ := exists_sharp_gaussian_bounds hc
  let L₀ : ℝ := max Lb Lc
  let K : ℝ := max Kb (max 3 (max (1 / m) (C * (2 + A))))
  have hL₀b : Lb ≤ L₀ := le_max_left _ _
  have hL₀c : Lc ≤ L₀ := le_max_right _ _
  have hKbase : Kb ≤ K := le_max_left _ _
  have hKthree : 3 ≤ K := le_max_of_le_right (le_max_left _ _)
  have hKm : 1 / m ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hKsharp : C * (2 + A) ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hK1 : 1 ≤ K := hKb.trans hKbase
  have hKC : C ≤ K := (by nlinarith only [hC, hA] : C ≤ C * (2 + A)).trans hKsharp
  have hKCA : C * A ≤ K := (by nlinarith only [hC] : C * A ≤ C * (2 + A)).trans hKsharp
  have hK2C : 2 * C ≤ K := (by nlinarith only [hC, hA] : 2 * C ≤ C * (2 + A)).trans hKsharp
  refine ⟨L₀, hLb.trans hL₀b, K, hK1, ?_⟩
  intro α L hL
  obtain ⟨Nb, hNb, hdata⟩ := hbase α L (hL₀b.trans hL)
  obtain ⟨Ncore, _hNcore, hclear⟩ := hcore α
  obtain ⟨S, hS⟩ := eventually_atTop.mp (RadialFiniteWeber.eventually_moving_data_window (α : ℝ) L 2 α.property.1 α.property.2)
  obtain ⟨Nr, _hNr, hrad⟩ := RadialCore.exists_uniform_radius_ge βlo hβlo (max 0 S) (le_max_left _ _)
  let N : ℕ := max Nb (max Nc (max Ncore Nr))
  have hN : 2 ≤ N := hNb.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T : ℝ := R ^ (α : ℝ)
  let b : ℝ := 2 * (n : ℝ) / R ^ 2
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  change L < T ∧ T < R ∧ 1 ≤ K * b ∧ b ≤ K ∧ ∀ η ∈ Icc L T, 2 * η ≤ R ∧ 1 ≤ R - η ∧ 4 ≤ Γ η ∧ η ≤ K * (Γ η / 2) ∧ |deriv Γ η| ≤ K ∧ η * |deriv (deriv Γ) η| ≤ K ∧ η ^ 2 * (Φ η) ^ 2 ≤ K ∧ |Γ η - b * η| ≤ K * (1 / η ^ 3 + η ^ 2 / R) ∧ |deriv Γ η - b| ≤ K * (1 / η ^ 4 + η / R) ∧ |deriv (deriv Γ) η| ≤ K * (1 / η ^ 5 + 1 / R)
  let βpos : Ioi (0 : ℝ) := ⟨(β : ℝ), β.property.1⟩
  have hβplus : βpos ∈ Jplus := ⟨hβloJ β hβ, β.property.2.le⟩
  have hchar := (radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).2 rfl
  have hnb : Nb ≤ n := (le_max_left Nb (max Nc (max Ncore Nr))).trans hn
  have hnc : Nc ≤ n := (le_max_left Nc (max Ncore Nr)).trans ((le_max_right Nb (max Nc (max Ncore Nr))).trans hn)
  have hncore : Ncore ≤ n := (le_max_left Ncore Nr).trans ((le_max_right Nc (max Ncore Nr)).trans ((le_max_right Nb (max Nc (max Ncore Nr))).trans hn))
  have hnr : Nr ≤ n := (le_max_right Ncore Nr).trans ((le_max_right Nc (max Ncore Nr)).trans ((le_max_right Nb (max Nc (max Ncore Nr))).trans hn))
  have hRlarge : max 0 S ≤ R := hrad n hnr (β : ℝ) (hβloJ β hβ) β.property.2.le U hU hmin R hchar.1 hchar.2
  obtain ⟨_hR2, _hLT, hhalf⟩ := hS R ((le_max_right 0 S).trans hRlarge)
  have hbclose : |b - Real.sqrt (β : ℝ)| < m := (hcoarse βpos hβplus n hnc U hU hmin).2
  have hb : m ≤ b ∧ b ≤ 3 := RadialFiniteWeber.moving_data_b_bounds hβlo hβlo1 (hβloJ β hβ) β.property.2 hbclose
  have hbK : 1 ≤ K * b := by nlinarith only [(div_le_iff₀ hm).mp hKm, mul_le_mul_of_nonneg_left hb.1 (zero_le_one.trans hK1)]
  obtain ⟨hLT, hTR, hscaled⟩ := hdata β hβ n hnb U hU hmin
  refine ⟨hLT, hTR, hbK, hb.2.trans hKthree, ?_⟩
  intro η hη
  have hη1 : 1 ≤ η := hLb.trans (hL₀b.trans (hL.trans hη.1))
  have hη0 : 0 < η := lt_of_lt_of_le zero_lt_one hη1
  have hηhalf : 2 * η ≤ R := (mul_le_mul_of_nonneg_left hη.2 (by norm_num : (0 : ℝ) ≤ 2)).trans hhalf
  have hηR : η ≤ R := by linarith only [hηhalf, hη0]
  obtain ⟨hr, hΓ4, hΓlower, hΓpbound, hΓppbound, hΦbound⟩ := hscaled η hη
  obtain ⟨_hΦclear, _hq0, _hq, _hqp, hΓ, hΓp, hΓpp⟩ := hclear βpos hβplus n hncore U hU hmin η ⟨hL₀c.trans (hL.trans hη.1), hη.2⟩
  obtain ⟨he3, he4, he5⟩ := hgauss η hη1
  have hΓcompare : η ≤ K * (Γ η / 2) := hΓlower.trans (mul_le_mul_of_nonneg_right hKbase (by linarith only [hΓ4]))
  have hηR2 : η / R ^ 2 ≤ 1 / R := (div_le_div_iff₀ (pow_pos hchar.1 2) hchar.1).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hηR hchar.1.le])
  refine ⟨hηhalf, hr, hΓ4, hΓcompare, hΓpbound.trans hKbase, hΓppbound.trans hKbase, hΦbound.trans hKbase, ?_, ?_, ?_⟩
  · exact hΓ.trans (calc
      C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η)) ≤ C * (η ^ 2 / R + A / η ^ 3) := mul_le_mul_of_nonneg_left (add_le_add (le_refl _) he3) hC.le
      _ = C * (η ^ 2 / R) + (C * A) * (1 / η ^ 3) := by ring
      _ ≤ K * (η ^ 2 / R) + K * (1 / η ^ 3) := add_le_add (mul_le_mul_of_nonneg_right hKC (div_nonneg (sq_nonneg _) hchar.1.le)) (mul_le_mul_of_nonneg_right hKCA (by positivity))
      _ = K * (1 / η ^ 3 + η ^ 2 / R) := by ring)
  · exact hΓp.trans (calc
      C * (η / R + Real.exp (-c * η ^ 2)) ≤ C * (η / R + A / η ^ 4) := mul_le_mul_of_nonneg_left (add_le_add (le_refl _) he4) hC.le
      _ = C * (η / R) + (C * A) * (1 / η ^ 4) := by ring
      _ ≤ K * (η / R) + K * (1 / η ^ 4) := add_le_add (mul_le_mul_of_nonneg_right hKC (div_nonneg hη0.le hchar.1.le)) (mul_le_mul_of_nonneg_right hKCA (by positivity))
      _ = K * (1 / η ^ 4 + η / R) := by ring)
  · exact hΓpp.trans (calc
      C * (1 / R + η / R ^ 2 + (1 + η) * Real.exp (-c * η ^ 2)) ≤ C * (1 / R + 1 / R + A / η ^ 5) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl _) hηR2) he5) hC.le
      _ = (2 * C) * (1 / R) + (C * A) * (1 / η ^ 5) := by ring
      _ ≤ K * (1 / R) + K * (1 / η ^ 5) := add_le_add (mul_le_mul_of_nonneg_right hK2C (by positivity)) (mul_le_mul_of_nonneg_right hKCA (by positivity))
      _ = K * (1 / η ^ 5 + 1 / R) := by ring)

end GiantVortex.RadialTrueOverlap
end
