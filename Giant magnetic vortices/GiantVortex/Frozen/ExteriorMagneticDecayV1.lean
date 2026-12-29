module

public import GiantVortex.ExteriorBesselRates
public import GiantVortex.ModifiedBesselModes

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorMagneticDecay (u : Ioi (0 : ℝ)) : ℝ :=
  ModifiedBessel.k1 exteriorMagneticRate u

end GiantVortex
end
