module

import GiantVortex.Internal.SurfaceEnergyCharacterizationProviderV1
public import GiantVortex.Frozen.SurfaceEnergyV1

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex

open PlanarEnergyLocal PlanarEnergyIntegrability

/-- Complete source limit characterization, uniqueness, and integral representation. -/
theorem surfaceEnergy_characterization
    (β : Set.Ioo (0 : ℝ) 4) :
    (∀ s : ℝ,
      Tendsto
        (fun L : ℝ =>
          (∫ y : ℝ in Ioi (-L),
            densityE (β : ℝ)
              ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
              (deriv (interfaceOrbit β).1 y)
              (deriv (interfaceOrbit β).2 y)) -
          (β : ℝ) * L) atTop (𝓝 s) ↔
        s = surfaceEnergy β) ∧
    surfaceEnergy β =
      ∫ y : ℝ,
        renorm (β : ℝ)
          (fun z : ℝ =>
            densityE (β : ℝ)
              ((interfaceOrbit β).1 z) ((interfaceOrbit β).2 z)
              (deriv (interfaceOrbit β).1 z)
              (deriv (interfaceOrbit β).2 z)) y :=

by
  exact GiantVortex.Internal.surfaceEnergy_characterization_v1 β

end GiantVortex

end

