module

public import GiantVortex.RadialMinimizerUnitOriginJets
public import GiantVortex.OriginJetDegreeConstants

/-! Origin powers with universal polynomial degree constants. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem unit_origin_uniform_jets_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    let m : ℝ := (n / 3 : ℕ)
    ∀ r ∈ Ioc (0 : ℝ) 1,
      |U.1 r| ≤ U.1 1 * r ^ m ∧
      |deriv U.1 r| ≤ (12 * (n : ℝ) * U.1 1) * r ^ (m - 1) ∧
      |deriv (deriv U.1) r| ≤ (4 * (n : ℝ) ^ 2 * U.1 1) * r ^ (m - 2) := by
  have hm := degree_origin_exponent_bounds hn
  have hC := origin_jet_degree_constants_le (by exact_mod_cast hn) hm.1 hm.2.1 hβ4
  have hC₁ : ((n : ℝ) ^ 2 + β) * U.1 1 / (n / 3 : ℕ) ≤ 12 * (n : ℝ) * U.1 1 := by
    simpa only [div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_right hC.1 (hU.2.2.2.1 1 zero_lt_one).1
  have hC₂ : ((n : ℝ) ^ 2 + β) * U.1 1 +
      ((n : ℝ) ^ 2 + β) * U.1 1 / (n / 3 : ℕ) ≤ 4 * (n : ℝ) ^ 2 * U.1 1 := by
    simpa only [add_mul, div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_right hC.2 (hU.2.2.2.1 1 zero_lt_one).1
  exact fun r hr => ⟨(unit_origin_power_jets_of_minimum hn hβ hβ4 hU hmin hR hE r hr).1,
    (unit_origin_power_jets_of_minimum hn hβ hβ4 hU hmin hR hE r hr).2.1.trans
      (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_pos_of_pos hr.1 _).le),
    (unit_origin_power_jets_of_minimum hn hβ hβ4 hU hmin hR hE r hr).2.2.trans
      (mul_le_mul_of_nonneg_right hC₂ (Real.rpow_pos_of_pos hr.1 _).le)⟩

end GiantVortex.RadialOrigin
end
