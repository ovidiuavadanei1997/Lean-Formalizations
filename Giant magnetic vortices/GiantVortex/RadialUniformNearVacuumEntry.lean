module

public import GiantVortex.RadialUniformBoundaryValues
import GiantVortex.Frozen.InterfaceUniformTailsV1
import Mathlib.Tactic.Linarith

/-! Uniform near-vacuum entry at every sufficiently large fixed cutoff. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

/-- Canonical right tails and fixed-window convergence give a near-vacuum scalar
entry and a common magnetic amplitude at each later cutoff. The degree threshold
may depend on that cutoff, but is uniform over the parameter and all minimizers. -/
theorem exists_uniform_near_vacuum_entry
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      1 ≤ R + K ∧ 1 - ε ≤ U.1 (R + K) ∧
        (n : ℝ) / (R + K) * U.2 (R + K) ≤ 1 := by
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  obtain ⟨_orders, htails⟩ := interface_uniform_tails
  obtain ⟨c, hc, hbounds, _hcontinuity⟩ := htails J hJ.closure
  obtain ⟨C, _hC, hb⟩ := hbounds 0
  have ht : Tendsto (fun K : ℝ => C * Real.exp (-c * K)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.eventually_lt_const hδ)
  refine ⟨max 1 T, le_max_left 1 T, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left 1 T).trans hK
  have hsmall := hT K ((le_max_right 1 T).trans hK)
  obtain ⟨N, hN, hvalues⟩ := RadialCompactness.exists_uniform_boundary_value_cutoff
    J hJ K (zero_le_one.trans hK1) δ hδ
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin R
  have htail := (hb β hβ).2 K hK1
  simp only [iteratedDeriv_zero] at htail
  have hclose := hvalues ⟨β, hβ⟩ n hn U hU hmin K
    ⟨by linarith only [hK1], le_rfl⟩
  change |U.1 (R + K) - (interfaceOrbit β).1 K| +
    |(n : ℝ) / (R + K) * U.2 (R + K) - (interfaceOrbit β).2 K| < δ at hclose
  have hR := ((radialMagneticRadius_characterization (hN.trans hn)
    β.property.1 hU hmin R).mpr rfl).1
  refine ⟨by linarith only [hR, hK1], ?_, ?_⟩
  · linarith only [htail, hsmall, hclose,
      show δ ≤ ε / 2 from min_le_left _ _,
      le_abs_self (1 - (interfaceOrbit β).1 K),
      neg_abs_le (U.1 (R + K) - (interfaceOrbit β).1 K),
      abs_nonneg ((interfaceOrbit β).2 K),
      abs_nonneg ((n : ℝ) / (R + K) * U.2 (R + K) - (interfaceOrbit β).2 K)]
  · linarith only [htail, hsmall, hclose,
      show δ ≤ 1 / 4 from min_le_right _ _,
      le_abs_self ((interfaceOrbit β).2 K),
      le_abs_self ((n : ℝ) / (R + K) * U.2 (R + K) - (interfaceOrbit β).2 K),
      abs_nonneg (1 - (interfaceOrbit β).1 K),
      abs_nonneg (U.1 (R + K) - (interfaceOrbit β).1 K)]

end GiantVortex.RadialExterior
end
