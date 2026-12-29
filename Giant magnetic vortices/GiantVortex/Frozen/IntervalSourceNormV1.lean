module

public import GiantVortex.Frozen.IntervalWeightedQuotientV1

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

@[expose] def sourceNorm {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (f : C(Icc a b, ℝ)) : ℝ := ‖quotient w f hw‖

end GiantVortex.IntervalC1
end
