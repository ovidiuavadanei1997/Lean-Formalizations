module

public import GiantVortex.Frozen.ExteriorMagneticDecayV1
public import GiantVortex.Frozen.ExteriorMagneticGrowthV1

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorMagneticGreen (u s : Ioi (0 : ℝ)) : ℝ :=
  if u ≤ s then
    (exteriorMagneticDecay u * exteriorMagneticGrowth s -
      exteriorMagneticGrowth u * exteriorMagneticDecay s) / (s : ℝ)
  else 0

end GiantVortex
end
