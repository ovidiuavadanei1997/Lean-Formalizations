module

public import Mathlib.Topology.ContinuousMap.Compact

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

@[expose] def quotient {a b : ℝ} (w f : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) : C(Icc a b, ℝ) :=
  ⟨fun x => f x / w x, f.continuous.div w.continuous hw⟩

end GiantVortex.IntervalC1
end
