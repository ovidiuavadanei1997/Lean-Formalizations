module

public import GiantVortex.ExteriorC2Space
public import GiantVortex.Frozen.ModifiedBesselIV1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Common notation for the two right-tail equations. The parameter none denotes
the planar problem and some R denotes the translated radial problem. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.RightTail

@[expose] def large (r : Option ℝ) (q : ℝ) : Prop :=
  ∀ R, r = some R → 1 ≤ R ∧ 8 ≤ q * R

@[expose] def mode (r : Option ℝ) (q : ℝ) (ν : Fin 2) (y : ℝ) : ℝ :=
  match r with
  | none => Real.exp (-q * y)
  | some R => Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) *
      ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)

@[expose] def kernel (r : Option ℝ) (q : ℝ) (ν : Fin 2) (y s : ℝ) : ℝ :=
  match r with
  | none => Real.sinh (q * (s-y)) / q
  | some R =>
    let f := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * (R + z)) * Real.cosh t)
    let g := fun z => ModifiedBessel.I ν.val (q * (R + z))
    (R+s) * (f y * g s - g y * f s)

end GiantVortex.RightTail
end
