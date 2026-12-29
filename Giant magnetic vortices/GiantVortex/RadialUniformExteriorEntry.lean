module

public import GiantVortex.RadialUniformBoundaryValues
import GiantVortex.Frozen.InterfaceUniformTailsV1
import Mathlib.Tactic.Linarith

/-! A fixed uniform exterior entry point produced from the canonical interface
tails and the actual all-minimizer qualitative boundary theorem. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

theorem exists_uniform_exterior_entry
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      1 ≤ R + K ∧ 1 / 2 ≤ U.1 (R + K) ∧
        (n : ℝ) / (R + K) * U.2 (R + K) ≤ 1 := by
  obtain ⟨_orders, htails⟩ := interface_uniform_tails
  obtain ⟨c, hc, hbounds, _hcontinuity⟩ := htails J hJ.closure
  obtain ⟨C, _hC, hb⟩ := hbounds 0
  have ht : Tendsto (fun K : ℝ => C * Real.exp (-c * K)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C
  obtain ⟨K, hK, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨N, hN, hvalues⟩ := RadialCompactness.exists_uniform_boundary_value_cutoff
    J hJ K (zero_le_one.trans hK) (1 / 4) (by norm_num)
  refine ⟨K, hK, N, hN, ?_⟩
  intro β hβ n hn U hU hmin R
  have htail := (hb β hβ).2 K hK
  simp only [iteratedDeriv_zero] at htail
  have hclose := hvalues ⟨β, hβ⟩ n hn U hU hmin K
    ⟨by linarith only [hK], le_rfl⟩
  change |U.1 (R + K) - (interfaceOrbit β).1 K| +
    |(n : ℝ) / (R + K) * U.2 (R + K) - (interfaceOrbit β).2 K| < 1 / 4 at hclose
  have hR := ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).mpr rfl).1
  refine ⟨by linarith only [hR, hK], ?_, ?_⟩
  · have hp := le_abs_self (1 - (interfaceOrbit β).1 K)
    have he := neg_abs_le (U.1 (R + K) - (interfaceOrbit β).1 K)
    linarith only [htail, hsmall, hclose, hp, he,
      abs_nonneg ((interfaceOrbit β).2 K),
      abs_nonneg ((n : ℝ) / (R + K) * U.2 (R + K) - (interfaceOrbit β).2 K)]
  · have hp := le_abs_self ((interfaceOrbit β).2 K)
    have he := le_abs_self ((n : ℝ) / (R + K) * U.2 (R + K) - (interfaceOrbit β).2 K)
    linarith only [htail, hsmall, hclose, hp, he,
      abs_nonneg (1 - (interfaceOrbit β).1 K),
      abs_nonneg (U.1 (R + K) - (interfaceOrbit β).1 K)]

end GiantVortex.RadialExterior
end
