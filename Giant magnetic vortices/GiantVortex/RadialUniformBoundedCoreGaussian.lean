module

public import GiantVortex.RadialBoundedCouplingGaussian
public import GiantVortex.RadialBoundedCouplingRadius
import Mathlib.Tactic.Linarith

/-! Uniform whole-core Gaussian constants for every actual radial minimizer.
The Gaussian cutoff and constants are chosen before the degree, coupling,
minimizer, and its uniquely characterized magnetic radius. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_weighted_core_gaussian_le (b : ℝ) (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B) :
    ∃ A > 0, ∃ c > 0, ∃ L > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        ∀ u : ℝ, 0 < u → L ≤ R - u →
          u * U.1 u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2) := by
  obtain ⟨cR, hcR, C, hC, N0, hN0, hcoarse⟩ := exists_uniform_coarse_radius_bounds_le b hb B hB
  obtain ⟨N1, hN1⟩ := exists_nat_ge (4 / cR)
  refine ⟨Real.exp (2 * (1 / (4 * C)) * (C * (B + 4)) ^ 2), Real.exp_pos _,
    2 * (1 / (4 * C)), mul_pos (by norm_num) (one_div_pos.mpr (mul_pos (by norm_num) hC)),
    C * (B + 4), mul_pos hC (by linarith only [hB]), max N0 N1, hN0.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE u hu hfar
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hN0.trans hn0
  have hβ : 0 < β := hb.trans_le hβb
  have hcoarseR := hcoarse n hn0 β hβb hβB U hU hmin R hR hE
  have hnlarge : 4 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast (le_max_right N0 N1).trans hn)
  have hRlarge : 2 ≤ R := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hR.le).mp
    (by have h := (div_le_iff₀ hcR).mp hnlarge; nlinarith only [h, hcoarseR.1])
  exact scalar_weighted_gaussian_of_minimum_le hn2 hβ hβB hU hmin hC hRlarge hcoarseR.2 hE hu hfar

end GiantVortex.RadialCore
end
