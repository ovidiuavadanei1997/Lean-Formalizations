module

public import GiantVortex.Frozen.SurfaceEnergyLimitWellDefinedV1

public section

namespace GiantVortex

/-- The manuscript's unique renormalized surface-energy limit. -/
@[expose] noncomputable def surfaceEnergy
    (β : Set.Ioo (0 : ℝ) 4) : ℝ :=
  Classical.choose
    (PlanarEnergyLimits.surface_limit_well_defined β)

end GiantVortex

end
