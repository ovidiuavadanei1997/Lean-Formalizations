module

public import GiantVortex.Frozen.ExteriorC2SpaceV1

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorRadialCoordinate (R Y : Ioi (0 : ℝ)) :
    C(Ici (Y : ℝ), Ioi (0 : ℝ)) :=
  ⟨fun y => ⟨(R : ℝ) + (y : ℝ), add_pos R.property (Y.property.trans_le y.property)⟩,
    by fun_prop⟩

end GiantVortex
end
