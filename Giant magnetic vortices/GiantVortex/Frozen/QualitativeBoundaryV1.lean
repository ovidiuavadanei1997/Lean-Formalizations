module

import GiantVortex.Internal.QualitativeBoundaryProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Topology.Order.Compact

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 4.7: C¹ convergence to the affinely normalized canonical interface,
both at fixed coupling and uniformly in the stated compact-parameter
sequential sense. Coarse localization is discharged inside the proof. -/
theorem qualitative_boundary_convergence :
    (∀ β : Ioo (0 : ℝ) 4, ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j),
      Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) β (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) β V → radialEnergy (n j) β (U j) ≤ radialEnergy (n j) β V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) β.property.1 (hU j) (hmin j)
      let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ y ∈ Icc (-M) M,
          |Φ j y - (interfaceOrbit β).1 y| + |Γ j y - (interfaceOrbit β).2 y| +
            |deriv (Φ j) y - deriv (interfaceOrbit β).1 y| +
            |deriv (Γ j) y - deriv (interfaceOrbit β).2 y| < ε) ∧
    (∀ K : Set (Ioo (0 : ℝ) 4), IsCompact K →
      ∀ β : ℕ → Ioo (0 : ℝ) 4, (∀ j, β j ∈ K) →
      ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) (β j) (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) (β j) V →
        radialEnergy (n j) (β j) (U j) ≤ radialEnergy (n j) (β j) V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (β j).property.1 (hU j) (hmin j)
      let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ y ∈ Icc (-M) M,
          |Φ j y - (interfaceOrbit (β j)).1 y| + |Γ j y - (interfaceOrbit (β j)).2 y| +
            |deriv (Φ j) y - deriv (interfaceOrbit (β j)).1 y| +
            |deriv (Γ j) y - deriv (interfaceOrbit (β j)).2 y| < ε) :=

by
  exact GiantVortex.Internal.qualitative_boundary_v1

end GiantVortex
end

