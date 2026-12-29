module

public import GiantVortex.RadialMagneticRadiusExistence

/-! Provider for the exact public positive quartic-radius well-definedness theorem. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.Internal

theorem radialMagneticRadius_existsUnique_v1 {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) := by
  exact RadialMagnetic.exists_unique_positive_radius_of_minimum hn hβ hU hmin

end GiantVortex.Internal
end
