module

public import GiantVortex.Frozen.IntervalSourceNormV1
public import GiantVortex.Frozen.IntervalJetValueV1
public import GiantVortex.Frozen.IntervalJetVelocityV1

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

@[expose] def jetNorm {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) (z : Jet a b) : ℝ :=
  sourceNorm w0 h0 (value z) + sourceNorm w1 h1 (velocity z)

end GiantVortex.IntervalC1
end
