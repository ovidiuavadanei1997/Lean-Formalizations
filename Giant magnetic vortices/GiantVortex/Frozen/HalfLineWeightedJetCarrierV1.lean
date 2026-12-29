module

public import GiantVortex.Frozen.HalfLineWeightedJetSubmoduleV1

/-! Literal weighted C¹ semantics on the closed half-line. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

@[reducible, expose] def Jet (a : ℝ) (w0 w1 : C(Ici a, ℝ)) :=
  jetSubmodule a w0 w1

end GiantVortex.HalfLineC1
end
