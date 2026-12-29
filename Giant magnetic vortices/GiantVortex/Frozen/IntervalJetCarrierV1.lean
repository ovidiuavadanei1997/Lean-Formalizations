module

public import GiantVortex.Frozen.IntervalJetSubmoduleV1

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

@[reducible, expose] def Jet (a b : ℝ) := jetSubmodule a b

end GiantVortex.IntervalC1
end
