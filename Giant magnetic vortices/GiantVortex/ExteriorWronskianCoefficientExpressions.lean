module

public import GiantVortex.Frozen.ExteriorMagneticRawV1
public import GiantVortex.ExteriorRadialCoordinate
public import GiantVortex.Frozen.ExteriorMagneticGrowthV1
public import GiantVortex.Frozen.ExteriorScalarGrowthV1
public import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorMagneticWronskianCoefficient (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) : ℝ :=
  let u := exteriorRadialCoordinate R Y y
  let a1 : ℝ := (PairedHalfLineC2.fieldG z 0 y +
    (u : ℝ) * PairedHalfLineC2.fieldG z 1 y) / (n : ℝ)
  (exteriorMagneticRaw n hn R z y *
      deriv (fun v : ℝ => v * ModifiedBessel.I 1 (Real.sqrt 2 * v)) (u : ℝ) -
    a1 * exteriorMagneticGrowth u) / (u : ℝ)

@[expose] def exteriorScalarWronskianCoefficient (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) : ℝ :=
  let u := exteriorRadialCoordinate R Y y
  (u : ℝ) * (PairedHalfLineC2.fieldH z 0 y *
      deriv (fun v : ℝ => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * v)) (u : ℝ) -
    PairedHalfLineC2.fieldH z 1 y * exteriorScalarGrowth β u)

end GiantVortex
end
