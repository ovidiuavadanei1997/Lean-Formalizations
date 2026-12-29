module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
public section
open MeasureTheory
namespace GiantVortex.ModifiedBessel

@[expose] def I (ν : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
    Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t)

end GiantVortex.ModifiedBessel
end
