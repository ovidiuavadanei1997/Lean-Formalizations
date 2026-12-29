module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

@[expose] def K (ν : ℝ) (x : Ioi (0 : ℝ)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(x : ℝ) * Real.cosh t) * Real.cosh (ν * t)

end GiantVortex.ModifiedBessel
end
