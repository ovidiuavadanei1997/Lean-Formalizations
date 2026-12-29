module

public import GiantVortex.PlanarEnergyLimits

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PlanarEnergyLimits

open PlanarEnergyLocal PlanarEnergyIntegrability

theorem canonical_surface_limit_existsUnique (β : Set.Ioo (0 : ℝ) 4) :
    ∃! s : ℝ, Tendsto
      (fun L : ℝ =>
        (∫ y : ℝ in Ioi (-L),
          densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
            (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)) -
        (β : ℝ) * L) atTop (𝓝 s) := by
  let e := fun y : ℝ =>
    densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
      (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)
  have hrho : Integrable (renorm (β : ℝ) e) :=
    (canonical_renormalized_integrability β).2.2.1
  have hlim := source_truncation_tendsto_of_integrable_renorm hrho
  refine ⟨∫ y : ℝ, renorm (β : ℝ) e y, hlim, ?_⟩
  intro s hs
  exact tendsto_nhds_unique hs hlim

end GiantVortex.PlanarEnergyLimits

end
