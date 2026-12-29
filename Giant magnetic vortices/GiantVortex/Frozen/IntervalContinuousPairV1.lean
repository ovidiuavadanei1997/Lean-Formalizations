module

public import Mathlib.Topology.ContinuousMap.Compact

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

@[reducible, expose] def Pair (a b : ℝ) := C(Icc a b, ℝ) × C(Icc a b, ℝ)

end GiantVortex.IntervalC1
end
