module

public import GiantVortex.RadialMinimizerPowerJets
public import GiantVortex.OriginPowerL2
public import GiantVortex.OriginPowerTrace

/-! Zero traces and local square integrability of all three actual scalar jets, including degree two. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem scalar_origin_traces_and_memLp_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    Tendsto U.1 (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (deriv U.1) (𝓝[>] 0) (𝓝 0) ∧
    ∀ R > 0,
      MemLp U.1 2 (volume.restrict (Icc 0 R)) ∧
      MemLp (deriv U.1) 2 (volume.restrict (Icc 0 R)) ∧
      MemLp (deriv (deriv U.1)) 2 (volume.restrict (Icc 0 R)) := by
  have hσn : (7 / 4 : ℝ) < n :=
    lt_of_lt_of_le (by norm_num : (7 / 4 : ℝ) < 2) (by exact_mod_cast hn)
  obtain ⟨ρ, hρ, _, A, hA, hjets⟩ :=
    scalar_origin_jet_bounds_of_minimum hn hβ (by norm_num : (1 : ℝ) ≤ 7 / 4) hσn hU hmin
  obtain ⟨hφ, _⟩ := RadialVariation.scalar_regularity_of_minimum hU hmin
  have hφD : ContDiffOn ℝ 1 (deriv U.1) (Ioi 0) :=
    hφ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hKA : 0 ≤ ((n : ℝ) ^ 2 + β) * A :=
    mul_nonneg (add_nonneg (sq_nonneg (n : ℝ)) hβ.le) hA
  have hD : 0 ≤ ((n : ℝ) ^ 2 + β) * A / (7 / 4) := div_nonneg hKA (by norm_num)
  have hφDD : ContinuousOn (deriv (deriv U.1)) (Ioi 0) :=
    hφD.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  refine ⟨hU.2.2.2.2.1,
    tendsto_zero_of_positive_power_bound (σ := 7 / 4 - 1) hρ (by norm_num)
      (fun r hr => (hjets r hr).2.1), ?_⟩
  intro R hR
  exact ⟨memLp_two_Icc_of_near_origin hρ hR hφ.continuousOn
      (memLp_two_Ioc_of_power_bound (σ := 7 / 4) hρ.le (by norm_num) hA hφ.continuousOn
        (fun r hr => (hjets r hr).1)),
    memLp_two_Icc_of_near_origin hρ hR hφD.continuousOn
      (memLp_two_Ioc_of_power_bound (σ := 7 / 4 - 1) hρ.le (by norm_num) hD hφD.continuousOn
        (fun r hr => (hjets r hr).2.1)),
    memLp_two_Icc_of_near_origin hρ hR hφDD
      (memLp_two_Ioc_of_power_bound (σ := 7 / 4 - 2) hρ.le (by norm_num) (add_nonneg hKA hD) hφDD
        (fun r hr => (hjets r hr).2.2))⟩

end GiantVortex.RadialOrigin
end
