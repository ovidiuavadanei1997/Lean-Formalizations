module

public import GiantVortex.Frozen.HalfLineWeightedJetCarrierV1

/-! Literal weighted C¹ semantics on the closed half-line. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

@[expose] def value {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : Jet a w0 w1) : C(Ici a, ℝ) :=
  w0 * z.val.fst.toContinuousMap

end GiantVortex.HalfLineC1
end
