module

public import GiantVortex.ExteriorBesselRates
public import GiantVortex.ModifiedBesselAmplitudeNormalization

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorScalarCoefficient (β : Ioo (0 : ℝ) 4)
    (R : Ioi (0 : ℝ)) (Bhat : ℝ) : ℝ :=
  ModifiedBessel.scalarCoefficient (exteriorScalarRate β) R Bhat

end GiantVortex
end
