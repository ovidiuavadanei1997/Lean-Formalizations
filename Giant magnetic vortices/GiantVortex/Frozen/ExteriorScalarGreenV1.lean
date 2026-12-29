module

public import GiantVortex.Frozen.ExteriorScalarDecayV1
public import GiantVortex.Frozen.ExteriorScalarGrowthV1

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorScalarGreen (β : Ioo (0 : ℝ) 4) (u s : Ioi (0 : ℝ)) : ℝ :=
  if u ≤ s then
    (exteriorScalarDecay β u * exteriorScalarGrowth β s -
      exteriorScalarGrowth β u * exteriorScalarDecay β s) / (s : ℝ)⁻¹
  else 0

end GiantVortex
end
