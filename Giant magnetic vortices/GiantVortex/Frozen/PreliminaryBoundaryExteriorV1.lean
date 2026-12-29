module

import GiantVortex.Internal.PreliminaryBoundaryExteriorProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 9.5. Uniform preliminary boundary and exterior decompositions with the explicit two remainders. -/
theorem preliminary_boundary_exterior :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ M : ℝ, 1 ≤ M → 0 < ε M ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ hN : 2 ≤ N,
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
            let K := max K₀ (M + 1)
            let r := fun (d p : ℝ → ℝ) => ∫ y in Ioc (-M) K, ((R + y) * d y - R * p y)
            let E := fun (d p : ℝ → ℝ) => ∫ y in Ioi K, ((R + y) * d y - R * p y)
            M < R ∧
            (∫ y in Ioi (-M), (R + y) * h y) = R * (∫ y in Ioi (-M), H y) + r h H + E h H ∧
            (∫ y in Ioi (-M), (R + y) * j y) = R * (∫ y in Ioi (-M), D y) + r j D + E j D ∧
            |r h H / R| + |r j D / R| < δ ∧ |E h H| + |E j D| ≤ R * ε M :=

by exact GiantVortex.Internal.preliminary_boundary_exterior_v1

end GiantVortex
end

