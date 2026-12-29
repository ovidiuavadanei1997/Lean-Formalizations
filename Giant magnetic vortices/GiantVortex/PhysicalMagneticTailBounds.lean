module

public import GiantVortex.PhysicalMagneticVolterraBounds
public import GiantVortex.PhysicalMagneticDiscrepancyJets
public import GiantVortex.VolterraJetScaling

/-! The physical magnetic discrepancy has uniform radial factors throughout the scalar tail. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem magnetic_discrepancy_bounds_of_scalar_tail
    {n : ℕ} {β R t δ η : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (hsmall : ∀ r ∈ Ioc 0 t, |U.1 r| ≤ δ) (hη : R - η ∈ Ioc 0 t) :
    let H : ℝ → ℝ := fun s => (n : ℝ) / (R - s) * U.2 (R - s) -
      ((n : ℝ) / (R - s) - n * (R - s) / R ^ 2)
    |H η| ≤ (n : ℝ) * (R - η) ^ 2 * δ ^ 2 ∧
      |deriv H η| ≤ 3 * (n : ℝ) * (R - η) * δ ^ 2 := by
  intro H
  have hQ := magnetic_volterra_abs_bounds_of_scalar_tail hn hβ hβ4 hU hmin hR hE
    ht hδ hsmall hη
  have ha := (RadialVariation.classical_equations_of_minimum (by omega) hU hmin).2.1
  have hR0 : R ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hR).ne'
  dsimp only [H]
  rw [magnetic_discrepancy_value hR0 (sub_pos.mp hη.1),
    magnetic_discrepancy_deriv hR0 (sub_pos.mp hη.1)
      (((ha.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hη.1)).hasDerivAt)]
  exact scaled_volterra_jet_bounds (Nat.cast_nonneg n) hη.1 hQ.1 hQ.2

end GiantVortex.RadialCore
end
