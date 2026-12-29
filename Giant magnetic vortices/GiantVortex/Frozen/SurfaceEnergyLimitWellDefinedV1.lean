module

import GiantVortex.PlanarSurfaceLimitWellDefinedness
public import GiantVortex.PlanarEnergyLimits

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PlanarEnergyLimits

open PlanarEnergyLocal PlanarEnergyIntegrability

/-- Unique existence of the literal renormalized surface-energy limit on its whole valid parameter carrier. No scalar is selected. -/
theorem surface_limit_well_defined (β : Set.Ioo (0 : ℝ) 4) :
    ∃! s : ℝ, Tendsto
      (fun L : ℝ =>
        (∫ y : ℝ in Ioi (-L),
          densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
            (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)) -
        (β : ℝ) * L) atTop (𝓝 s) :=

by
  exact GiantVortex.PlanarEnergyLimits.canonical_surface_limit_existsUnique β

end GiantVortex.PlanarEnergyLimits

end

