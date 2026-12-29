module

import GiantVortex.Internal.MainAsymptoticsProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set
namespace GiantVortex

/-- Theorem 1.1. Uniform magnetic-radius and tension asymptotics for all
radial minimizers, with exact surface energy and tension at critical coupling. -/
theorem main_asymptotics :
    (∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let σ := Real.sqrt 2 * surfaceEnergy β
            |R - (Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ) -
              surfaceEnergy β / (2 * (β : ℝ)))| ≤ C / Real.sqrt (n : ℝ) ∧
            |radialEnergy n β U - (Real.sqrt (β : ℝ) * (n : ℝ) +
              Real.sqrt 2 * surfaceEnergy β * (β : ℝ) ^ (-(1 : ℝ) / 4) *
                Real.sqrt (n : ℝ))| ≤ C ∧
            |radialEnergy n β U - (Real.sqrt (β : ℝ) * (n : ℝ) +
              σ * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ))| ≤ C) ∧
    (∀ β : Ioo (0 : ℝ) 4, (β : ℝ) = 1 → surfaceEnergy β = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n 1 U →
      (∀ V, RadialAdmissible n 1 V → radialEnergy n 1 U ≤ radialEnergy n 1 V) →
        radialEnergy n 1 U = (n : ℝ)) :=

by exact GiantVortex.Internal.main_asymptotics_v1

end GiantVortex
end

