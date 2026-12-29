module

public import GiantVortex.RadialTrialEnergyBounds
public import GiantVortex.RadialMagneticEnergyIdentity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A common linear energy bound from the manuscript's admissible trial family. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialTrial

theorem exists_uniform_energy_upper_bound : ∃ C > 0,
    ∀ (n : ℕ), 1 ≤ n → ∀ β : ℝ, 0 ≤ β → β ≤ 4 →
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
      (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
      radialEnergy n β U ≤ C * (n : ℝ) := by
  obtain ⟨D, hD, hbound⟩ := exists_scalar_deriv_bound
  refine ⟨5 + 2 * D ^ 2, by positivity, ?_⟩
  intro n hn β hβ hβ4 U hmin
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  let R := Real.sqrt (n : ℝ)
  have hR : 0 < R := Real.sqrt_pos.mpr hnpos
  have hsq : R ^ 2 = n := Real.sq_sqrt hnpos.le
  have hRn : R ≤ n := by nlinarith only [hsq, hnR, hR]
  have hRone : R + 1 ≤ 2 * (n : ℝ) := by linarith only [hRn, hnR]
  have hsq4 : (R + 1) ^ 2 ≤ 4 * (n : ℝ) := by nlinarith only [hsq, hRn, hnR]
  have hmag : (n : ℝ) ^ 2 / R ^ 2 = n := by rw [hsq]; field_simp
  have htotal := (hmin (scalar R, magnetic R) (admissible_trial n β hR)).trans
    (trial_energy_le n hβ hR hD.le (hbound R))
  rw [hmag] at htotal
  have hg := mul_le_mul_of_nonneg_right hRone (sq_nonneg D)
  have hp := mul_le_mul_of_nonneg_left hsq4 (div_nonneg hβ (show (0 : ℝ) ≤ 4 by norm_num))
  have hb := mul_le_mul_of_nonneg_right hβ4 hnpos.le
  nlinarith only [htotal, hg, hp, hb]

theorem exists_uniform_radius_lower_bound : ∃ c > 0,
    ∀ (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β → β ≤ 4 →
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
      (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
      ∀ R : ℝ, 0 < R →
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
      c * (n : ℝ) ≤ R ^ 2 := by
  obtain ⟨C, hC, henergy⟩ := exists_uniform_energy_upper_bound
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro n hn β hβ hβ4 U hU hmin R hR hE
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := (RadialMagnetic.magnetic_energy_le_total_of_minimum hn hβ hU hmin hR hE).trans
    (henergy n (by omega) β hβ.le hβ4 U hmin)
  have hprod := (div_le_iff₀ (sq_pos_of_pos hR)).mp h
  have hcancel : (n : ℝ) ≤ C * R ^ 2 := (mul_le_mul_iff_right₀ hnR).mp (by
    nlinarith only [hprod])
  have hdiv : (n : ℝ) / C ≤ R ^ 2 := (div_le_iff₀ hC).mpr (by
    simpa only [mul_comm] using hcancel)
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

end GiantVortex.RadialTrial
end
