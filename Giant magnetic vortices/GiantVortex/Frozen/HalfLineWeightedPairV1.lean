module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Normalized value and velocity coordinates with the manuscript's sum norm. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction
namespace GiantVortex.HalfLineC1

@[reducible, expose] def Pair (a : ℝ) :=
  WithLp 1 ((Ici a →ᵇ ℝ) × (Ici a →ᵇ ℝ))

end GiantVortex.HalfLineC1
end
