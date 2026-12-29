module

public import GiantVortex.Frozen.SurfaceEnergyV1

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.Internal

open PlanarEnergyLocal PlanarEnergyIntegrability

/-- Complete source limit characterization and its integral representation. -/
theorem surfaceEnergy_characterization_v1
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
              (deriv (interfaceOrbit β).2 z)) y := by
  have hchosen := Classical.choose_spec
    (PlanarEnergyLimits.surface_limit_well_defined β)
  have hself :
      Tendsto
        (fun L : ℝ =>
          (∫ y : ℝ in Ioi (-L),
            densityE (β : ℝ)
              ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
              (deriv (interfaceOrbit β).1 y)
              (deriv (interfaceOrbit β).2 y)) -
          (β : ℝ) * L) atTop (𝓝 (surfaceEnergy β)) :=
    hchosen.1
  constructor
  · intro s
    constructor
    · intro hs
      exact hchosen.2 s hs
    · intro hs
      rw [hs]
      exact hself
  · exact tendsto_nhds_unique hself
      (PlanarEnergyLimits.source_truncation_tendsto_of_integrable_renorm
        (canonical_renormalized_integrability β).2.2.1)

end GiantVortex.Internal

end
