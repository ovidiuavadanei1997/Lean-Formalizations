module

public import GiantVortex.Frozen.IntervalJetCarrierV1

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

@[expose] def velocity {a b : ℝ} (z : Jet a b) : C(Icc a b, ℝ) := z.val.2

end GiantVortex.IntervalC1
end
