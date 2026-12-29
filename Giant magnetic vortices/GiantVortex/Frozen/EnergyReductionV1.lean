module

import GiantVortex.Internal.EnergyReductionProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set
namespace GiantVortex

/-- Proposition 12.3. Simultaneous bounded errors in the reduced energy and first variation. -/
theorem energy_reduction :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            |radialEnergy n β U - ((n : ℝ)^2 / R^2 + (β : ℝ) / 4 * R^2 + surfaceEnergy β * R)| ≤ C ∧
            |R * (-2 * (n : ℝ)^2 / R^3 + (β : ℝ) / 2 * R + surfaceEnergy β)| ≤ C :=

by exact GiantVortex.Internal.energy_reduction_v1

end GiantVortex
end

