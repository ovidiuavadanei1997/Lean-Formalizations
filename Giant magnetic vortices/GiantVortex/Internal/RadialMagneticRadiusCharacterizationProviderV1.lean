module

public import GiantVortex.Frozen.RadialMagneticRadiusV1

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.Internal

/-- Positivity and the full quartic origin expansion characterize the selected radius uniquely. -/
theorem radialMagneticRadius_characterization_v1 {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (S : ℝ) :
    (0 < S ∧ (fun r => U.2 r - (1 - r ^ 2 / S ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4)) ↔ S = radialMagneticRadius hn hβ hU hmin := by
  constructor
  · exact fun hS => (radialMagneticRadius_existsUnique hn hβ hU hmin).choose_spec.2 S hS
  · exact fun hS => hS.symm ▸ (radialMagneticRadius_existsUnique hn hβ hU hmin).choose_spec.1

end GiantVortex.Internal
end
