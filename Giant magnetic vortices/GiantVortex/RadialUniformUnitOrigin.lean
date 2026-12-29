module

public import GiantVortex.RadialMinimizerUniformOriginJets
public import GiantVortex.RadialUnitOriginIntegral
public import GiantVortex.RadialRadiusThreshold
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1

/-! Actual uniform unit-core jet bounds, with the radius threshold produced internally. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem exists_uniform_unit_origin_jets (b : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, 6 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ 4 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        let m : ℝ := (n / 3 : ℕ)
        ∀ r ∈ Ioc (0 : ℝ) 1,
          |U.1 r| ≤ U.1 1 * r ^ m ∧
          |deriv U.1 r| ≤ (12 * (n : ℝ) * U.1 1) * r ^ (m - 1) ∧
          |deriv (deriv U.1) r| ≤ (4 * (n : ℝ) ^ 2 * U.1 1) * r ^ (m - 2) := by
  obtain ⟨N₀, _, hlarge⟩ := RadialCore.exists_uniform_radius_ge b hb 2 (by norm_num)
  refine ⟨max 6 N₀, le_max_left _ _, ?_⟩
  intro n hn β hβb hβ4 U hU hmin
  have hchar := (radialMagneticRadius_characterization (show 2 ≤ n by omega)
    (hb.trans_le hβb) hU hmin _).mpr rfl
  exact unit_origin_uniform_jets_of_minimum (by omega) (hb.trans_le hβb) hβ4 hU hmin
    (hlarge n (by omega) β hβb hβ4 U hU hmin _ hchar.1 hchar.2) hchar.2

theorem exists_uniform_unit_origin_integrals (b : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, 6 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ 4 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        MemLp (deriv (deriv U.1)) 2 (volume.restrict (Ioc 0 1)) ∧
        MemLp (fun r => deriv U.1 r / r) 2 (volume.restrict (Ioc 0 1)) ∧
        MemLp (fun r => (n : ℝ) ^ 2 * U.2 r ^ 2 * (U.1 r / r ^ 2)) 2
          (volume.restrict (Ioc 0 1)) ∧
        (∫ r in Ioc (0 : ℝ) 1,
          deriv (deriv U.1) r ^ 2 + (deriv U.1 r / r) ^ 2 +
            ((n : ℝ) ^ 2 * U.2 r ^ 2 * (U.1 r / r ^ 2)) ^ 2) ≤
          161 * (n : ℝ) ^ 4 * U.1 1 ^ 2 := by
  obtain ⟨N₀, _, hlarge⟩ := RadialCore.exists_uniform_radius_ge b hb 2 (by norm_num)
  refine ⟨max 6 N₀, le_max_left _ _, ?_⟩
  intro n hn β hβb hβ4 U hU hmin
  have hchar := (radialMagneticRadius_characterization (show 2 ≤ n by omega)
    (hb.trans_le hβb) hU hmin _).mpr rfl
  exact unit_origin_integral_of_minimum (by omega) (hb.trans_le hβb) hβ4 hU hmin
    (hlarge n (by omega) β hβb hβ4 U hU hmin _ hchar.1 hchar.2) hchar.2

end GiantVortex.RadialOrigin
end
