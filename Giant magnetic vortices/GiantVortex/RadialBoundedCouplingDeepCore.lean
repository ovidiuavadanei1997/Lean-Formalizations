module

public import GiantVortex.RadialUniformBoundedCoreGaussian
public import GiantVortex.RadialBoundedCouplingInner
public import GiantVortex.RadialVolterraIntegrability
public import GiantVortex.RadialDeepCoreIntegral
public import GiantVortex.RadialDeepCoreAbsorption
import Mathlib.Tactic.Linarith

/-! Uniform scaled deep-core source control produced from full radial minimality. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_scaled_deep_core_bound_le (b : ℝ) (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B) :
    ∃ D > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        R ^ 3 * (∫ u in (0 : ℝ)..(R / 2), U.2 u * U.1 u ^ 2 / u) ≤ D := by
  obtain ⟨A, hA, c, hc, L, hL, NG, hNG, hgauss⟩ := exists_uniform_weighted_core_gaussian_le b hb B hB
  obtain ⟨D, hD, habs⟩ := exists_scaled_deep_core_bound hA hc
  obtain ⟨cR, hcR, C, hC, NR, hNR, hcoarse⟩ := exists_uniform_coarse_radius_bounds_le b hb B hB
  let T : ℝ := max L 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  obtain ⟨N1, hN1⟩ := exists_nat_ge (4 * T ^ 2 / cR)
  obtain ⟨NB, hNB⟩ := exists_nat_ge (4 * (B + 1))
  refine ⟨D, hD, max 5 (max NB (max NG (max NR N1))), le_max_left _ _, ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE
  have hn5 : 5 ≤ n := by omega
  have hnG : NG ≤ n := by omega
  have hnR : NR ≤ n := by omega
  have hn1 : N1 ≤ n := by omega
  have hnB : NB ≤ n := by omega
  have hlargeB : 4 * (B + 1) ≤ (n : ℝ) := hNB.trans (by exact_mod_cast hnB)
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hdegree : 4 * (B + 1) ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hlargeB, hnreal, sq_nonneg ((n : ℝ) - 1)]
  have hβ : 0 < β := hb.trans_le hβb
  have hscale := (hcoarse n hnR β hβb hβB U hU hmin R hR hE).1
  have hlarge : 4 * T ^ 2 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast hn1)
  have hRT : 2 * T ≤ R := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2 * T) hR.le).mp
    (by have h := (div_le_iff₀ hcR).mp hlarge; nlinarith only [h, hscale])
  have hR2 : 2 ≤ R := by linarith only [hT1, hRT]
  have hG : ∀ u ∈ Ioc 0 (R / 2),
      u * U.1 u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2) := by
    intro u hu
    exact hgauss n hnG β hβb hβB U hU hmin R hR hE u hu.1
      (by have hLT : L ≤ T := le_max_left _ _; linarith only [hLT, hRT, hu.2])
  exact habs R hR2 _ (deep_core_source_integral_le hA.le hc.le hR2
    (fun u hu => (RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2 u hu.1)
    (fun u hu => (hU.2.2.2.1 u hu.1).1)
    (normalized_inner_bound_of_minimum_le (by omega) hβ hβB hdegree hU hmin hR2 hE) hG
    (magnetic_source_intervalIntegrable (by omega) hU (half_pos hR)))

end GiantVortex.RadialCore
end
