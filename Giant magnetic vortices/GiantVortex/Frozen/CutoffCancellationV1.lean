module

import GiantVortex.Internal.CutoffCancellationProviderV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import GiantVortex.PlanarEnergyLocal

public section

open Set MeasureTheory

namespace GiantVortex

open PlanarEnergyLocal

/-- Joint source energy and virial cutoff cancellation with common compact-family constants. -/
theorem cutoff_cancellation
    (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ β ∈ J,
      let h := fun y : ℝ =>
        densityH (β : ℝ) ((interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).1 y)
      let j := fun y : ℝ =>
        densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y)
      ∀ n : ℕ, 1 ≤ n →
      ∀ R : ℝ, 0 < R →
      ∀ M : ℝ, 1 ≤ M →
        |((n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 4 * (R - M) ^ 2 +
            R * (∫ y : ℝ in Ioi (-M), h y) +
            (∫ y : ℝ in Ioi (-M), y * h y)) -
          ((n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 4 * R ^ 2 +
            surfaceEnergy β * R)| ≤
          B + B * R * Real.exp (-c * M ^ 2) ∧
        |(-2 * (n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 2 * (R - M) ^ 2 +
            2 * R * (∫ y : ℝ in Ioi (-M), j y) +
            2 * (∫ y : ℝ in Ioi (-M), y * j y)) -
          (-2 * (n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 2 * R ^ 2 +
            surfaceEnergy β * R)| ≤
          B + B * R * Real.exp (-c * M ^ 2) :=

by
  exact GiantVortex.Internal.cutoff_cancellation_v1 J hJ

end GiantVortex

end

