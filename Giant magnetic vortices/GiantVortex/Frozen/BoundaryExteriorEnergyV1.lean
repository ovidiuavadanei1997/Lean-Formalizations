module

import GiantVortex.Internal.BoundaryExteriorEnergyProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set
namespace GiantVortex

/-- Lemma 12.1. Bounded errors for both weighted tail integrals over every allowed logarithmic window. -/
theorem boundary_exterior_energy :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            let H := fun y => (deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            let D := fun y => (g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              let E := fun (d p : ℝ → ℝ) => ∫ y in Ioi (-M), (R + y) * (d y - p y)
              M < R ∧ |E h H| + |E j D| ≤ C ∧
              (∫ y in Ioi (-M), (R + y) * h y) =
                R * (∫ y in Ioi (-M), H y) + (∫ y in Ioi (-M), y * H y) + E h H ∧
              (∫ y in Ioi (-M), (R + y) * j y) =
                R * (∫ y in Ioi (-M), D y) + (∫ y in Ioi (-M), y * D y) + E j D :=

by exact GiantVortex.Internal.boundary_exterior_energy_v1

end GiantVortex
end

