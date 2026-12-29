module

import GiantVortex.Internal.RadialMagneticRadiusExistenceProviderV1
public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
public import Mathlib.Analysis.Asymptotics.Defs

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex

/-- Unique positive magnetic radius with the full quartic origin characterization,
on the degree domain used by eventual large-degree boundary estimates. -/
theorem radialMagneticRadius_existsUnique {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) :=

by exact GiantVortex.Internal.radialMagneticRadius_existsUnique_v1 hn hβ hU hmin

end GiantVortex
end

