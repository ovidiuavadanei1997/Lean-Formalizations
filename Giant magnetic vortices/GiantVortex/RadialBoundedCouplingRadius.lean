module

public import GiantVortex.RadialCoarsePotentialBound
public import GiantVortex.RadialBoundedCouplingEnergy
public import GiantVortex.RadialCoarseRadiusBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform two-sided coarse radius bounds from the manuscript's minimization argument. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_coarse_radius_bounds_le (b : ℝ) (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c > 0, ∃ C > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        c * (n : ℝ) ≤ R ^ 2 ∧ R ^ 2 ≤ C * (n : ℝ) := by
  obtain ⟨c, hc, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  obtain ⟨C, hC, henergy⟩ := RadialTrial.exists_uniform_energy_upper_bound_le B hB
  obtain ⟨N, hN⟩ := exists_nat_ge (32 * C)
  refine ⟨c, hc, 32 * C / b, div_pos (mul_pos (by norm_num) hC) hb, max 2 N,
    le_max_left _ _, ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hβ : 0 < β := hb.trans_le hβb
  refine ⟨hlower n hn2 β hβ hβB U hU hmin R hR hE, ?_⟩
  have hNn : 32 * C ≤ (n : ℝ) := hN.trans (by exact_mod_cast (le_max_right 2 N).trans hn)
  have hpot := inner_potential_energy_bound_of_minimum hn2 hβ hU hmin hR hE
  have hupper := radius_upper_from_energy hβ hn0 hNn (henergy n hn1 β hβ.le hβB U hmin) hpot
  exact hupper.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * C) hb hβb) hn0.le)

end GiantVortex.RadialCore
end
