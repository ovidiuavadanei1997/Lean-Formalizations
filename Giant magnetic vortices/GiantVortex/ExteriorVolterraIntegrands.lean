module

public import GiantVortex.Frozen.ExteriorMagneticRawV1
public import GiantVortex.ExteriorRadialCoordinate
public import GiantVortex.Frozen.ExteriorMagneticGreenV1
public import GiantVortex.Frozen.ExteriorScalarGreenV1

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorMagneticIntegrand (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z : ExteriorC2Space β Y)
    (y s : Ici (Y : ℝ)) : ℝ :=
  exteriorMagneticGreen (exteriorRadialCoordinate R Y y) (exteriorRadialCoordinate R Y s) *
    (-4 * exteriorMagneticRaw n hn R z s * PairedHalfLineC2.fieldH z 0 s +
      2 * exteriorMagneticRaw n hn R z s * (PairedHalfLineC2.fieldH z 0 s) ^ 2)

@[expose] def exteriorScalarIntegrand (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z : ExteriorC2Space β Y)
    (y s : Ici (Y : ℝ)) : ℝ :=
  let u : ℝ := (R : ℝ) + (s : ℝ)
  let a : ℝ := exteriorMagneticRaw n hn R z s
  let H : ℝ := PairedHalfLineC2.fieldH z 0 s
  exteriorScalarGreen β (exteriorRadialCoordinate R Y y) (exteriorRadialCoordinate R Y s) *
    ((n : ℝ) ^ 2 / u ^ 2 * a ^ 2 - (n : ℝ) ^ 2 / u ^ 2 * a ^ 2 * H +
      3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3)

end GiantVortex
end
