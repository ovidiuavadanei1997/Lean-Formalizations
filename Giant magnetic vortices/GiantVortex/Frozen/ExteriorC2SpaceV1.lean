module

public import GiantVortex.PairedHalfLineC2Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
public section
open Set
namespace GiantVortex

@[reducible, expose] def ExteriorC2Space (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ)) :=
  PairedHalfLineC2.Jet (Y : ℝ)
    (PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt 2))
    (PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt (2 * (β : ℝ))))

end GiantVortex
end
