module

public import GiantVortex.ExteriorBesselRates
public import GiantVortex.ModifiedBesselModes

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorScalarDecay (β : Ioo (0 : ℝ) 4) (u : Ioi (0 : ℝ)) : ℝ :=
  ModifiedBessel.k0 (exteriorScalarRate β) u

end GiantVortex
end
