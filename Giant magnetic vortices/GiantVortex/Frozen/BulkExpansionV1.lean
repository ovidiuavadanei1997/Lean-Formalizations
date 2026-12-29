module

import GiantVortex.Internal.BulkExpansionProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

/-- Corollary 9.4. Simultaneous bulk expansions with a common Gaussian exponent for all logarithmic windows. -/
theorem bulk_expansion :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ c : ℝ, 0 < c ∧
      ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              M < R ∧
              |(∫ y in Ioc (-R) (-M), (R + y) * h y) - (β : ℝ) / 4 * (R - M)^2|
                ≤ C + C * R * Real.exp (-c * M^2) ∧
              |(∫ y in Ioc (-R) (-M), (R + y) * j y) - (β : ℝ) / 4 * (R - M)^2|
                ≤ C + C * R * Real.exp (-c * M^2) :=

by exact GiantVortex.Internal.bulk_expansion_v1

end GiantVortex
end

