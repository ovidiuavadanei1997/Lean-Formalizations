module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorMagneticRate : Ioi (0 : ℝ) :=
  ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num)⟩

@[expose] def exteriorScalarRate (β : Ioo (0 : ℝ) 4) : Ioi (0 : ℝ) :=
  ⟨Real.sqrt (2 * (β : ℝ)), Real.sqrt_pos.mpr (mul_pos (by norm_num) β.property.1)⟩

end GiantVortex
end
