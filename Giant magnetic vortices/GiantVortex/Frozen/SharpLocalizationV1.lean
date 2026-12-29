module

import GiantVortex.Internal.SharpLocalizationProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set
namespace GiantVortex

/-- Corollary 12.4. The unique positive zero of the reduced radius function and the sharp distance bound. -/
theorem sharp_localization :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, 1 ≤ n →
          let F := fun r : ℝ => -2 * (n : ℝ)^2 / r^3 + (β : ℝ) / 2 * r + surfaceEnergy β
          ∃ r : ℝ, 0 < r ∧ F r = 0 ∧ (∀ s : ℝ, 0 < s → F s = 0 → s = r) ∧
          ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            |R - r| ≤ C / R :=

by exact GiantVortex.Internal.sharp_localization_v1

end GiantVortex
end

