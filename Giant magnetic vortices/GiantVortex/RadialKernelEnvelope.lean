module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Elementary uniform envelopes for square-root ratios on a positive ray. -/

public section
namespace GiantVortex.RadialKernelEnvelope

/-- Beyond radius one, the square-root ratio admits a translated affine bound. -/
theorem sqrt_ratio_le_affine {u s : ℝ} (hu : 1 ≤ u) (hs : u ≤ s) :
    Real.sqrt (s / u) ≤ 1 + s - u := by
  refine (Real.sqrt_le_self_iff.mpr (Or.inr
    ((one_le_div (lt_of_lt_of_le zero_lt_one hu)).mpr hs))).trans ?_
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hu)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]

end GiantVortex.RadialKernelEnvelope
end
