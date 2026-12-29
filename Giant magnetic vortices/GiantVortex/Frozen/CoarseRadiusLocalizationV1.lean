module

import GiantVortex.Internal.CoarseRadiusLocalizationProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set
namespace GiantVortex

/-- Proposition 4.1: both coarse localization limits, uniformly over each
compact positive coupling interval and every full radial minimizer. -/
theorem coarse_radius_localization :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let R₀ := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
        |R / R₀ - 1| < ε ∧ |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| < ε :=

by exact GiantVortex.Internal.coarse_radius_localization_v1

end GiantVortex
end

