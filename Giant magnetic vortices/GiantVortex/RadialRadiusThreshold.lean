module

public import GiantVortex.RadialCoarseRadiusBounds
import Mathlib.Tactic.Linarith

/-! Uniform eventual lower bounds for the characterized magnetic radius. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_radius_ge (b : ℝ) (hb : 0 < b) (T : ℝ) (hT : 0 ≤ T) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ 4 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) → T ≤ R := by
  obtain ⟨c, hc, C, _hC, N0, hN0, hcoarse⟩ := exists_uniform_coarse_radius_bounds b hb
  obtain ⟨N1, hN1⟩ := exists_nat_ge (T ^ 2 / c)
  refine ⟨max N0 N1, hN0.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβ4 U hU hmin R hR hE
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn1 : N1 ≤ n := (le_max_right _ _).trans hn
  have hscale := (hcoarse n hn0 β hβb hβ4 U hU hmin R hR hE).1
  have hlarge : T ^ 2 / c ≤ (n : ℝ) := hN1.trans (by exact_mod_cast hn1)
  exact (sq_le_sq₀ hT hR.le).mp (by
    have h := (div_le_iff₀ hc).mp hlarge
    nlinarith only [h, hscale])

end GiantVortex.RadialCore
end
