module

public import GiantVortex.Frozen.IntervalGaussianWeightV1

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalGaussian

@[expose] def derivativeWeight {a b : ℝ} (ha : -1 < a) (c p : ℝ) :
    C(Icc a b, ℝ) :=
  ⟨fun x => (1 + (x : ℝ)) * weight ha c p x,
    (continuous_const.add continuous_subtype_val).mul (weight ha c p).continuous⟩

end GiantVortex.IntervalGaussian
end
