module

public import GiantVortex.RadialCoarsePotentialBound
public import GiantVortex.RadialMinimizerEnergyUpperBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform two-sided coarse radius bounds from the manuscript's minimization argument. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem radius_upper_from_energy {β n R C T : ℝ} (hβ : 0 < β) (hn : 0 < n)
    (hN : 32 * C ≤ n) (hT : T ≤ C * n)
    (hpot : β / 16 * R ^ 2 ≤ (1 + β * R ^ 2 / n ^ 2) * T) :
    R ^ 2 ≤ (32 * C / β) * n := by
  have hfac : 0 ≤ 1 + β * R ^ 2 / n ^ 2 := by positivity
  have h := hpot.trans (mul_le_mul_of_nonneg_left hT hfac)
  have heq : (1 + β * R ^ 2 / n ^ 2) * (C * n) = C * n + (C / n) * (β * R ^ 2) := by
    field_simp
  rw [heq] at h
  have hratio : C / n ≤ 1 / 32 := (div_le_iff₀ hn).mpr (by linarith only [hN])
  have herr := mul_le_mul_of_nonneg_right hratio (mul_nonneg hβ.le (sq_nonneg R))
  have hresult : R ^ 2 ≤ (32 * C * n) / β := (le_div_iff₀ hβ).mpr (by
    nlinarith only [h, herr])
  convert hresult using 1
  ring

theorem exists_uniform_coarse_radius_bounds (b : ℝ) (hb : 0 < b) :
    ∃ c > 0, ∃ C > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ 4 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        c * (n : ℝ) ≤ R ^ 2 ∧ R ^ 2 ≤ C * (n : ℝ) := by
  obtain ⟨c, hc, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound
  obtain ⟨C, hC, henergy⟩ := RadialTrial.exists_uniform_energy_upper_bound
  obtain ⟨N, hN⟩ := exists_nat_ge (32 * C)
  refine ⟨c, hc, 32 * C / b, div_pos (mul_pos (by norm_num) hC) hb, max 2 N,
    le_max_left _ _, ?_⟩
  intro n hn β hβb hβ4 U hU hmin R hR hE
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hβ : 0 < β := hb.trans_le hβb
  refine ⟨hlower n hn2 β hβ hβ4 U hU hmin R hR hE, ?_⟩
  have hNn : 32 * C ≤ (n : ℝ) := hN.trans (by exact_mod_cast (le_max_right 2 N).trans hn)
  have hpot := inner_potential_energy_bound_of_minimum hn2 hβ hU hmin hR hE
  have hupper := radius_upper_from_energy hβ hn0 hNn (henergy n hn1 β hβ.le hβ4 U hmin) hpot
  exact hupper.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * C) hb hβb) hn0.le)

end GiantVortex.RadialCore
end
