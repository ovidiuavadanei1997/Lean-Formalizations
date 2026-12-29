module

import GiantVortex.Internal.RadialMagneticRadiusCharacterizationProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusV1

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex

/-- Full source characterization and uniqueness of the magnetic radius on its valid domain. -/
theorem radialMagneticRadius_characterization {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (S : ℝ) :
    (0 < S ∧ (fun r => U.2 r - (1 - r ^ 2 / S ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4)) ↔ S = radialMagneticRadius hn hβ hU hmin :=

by exact GiantVortex.Internal.radialMagneticRadius_characterization_v1 hn hβ hU hmin S

end GiantVortex
end

