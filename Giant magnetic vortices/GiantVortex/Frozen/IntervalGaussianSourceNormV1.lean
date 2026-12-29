module

public import GiantVortex.Frozen.IntervalSourceNormV1
public import GiantVortex.IntervalGaussianWeightPositivity

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalGaussian

@[expose] def sourceNorm {a b : ℝ} (ha : -1 < a) (c p : ℝ)
    (F : C(Icc a b, ℝ)) : ℝ :=
  IntervalC1.sourceNorm (derivativeWeight ha c p)
    (fun x => ne_of_gt (derivativeWeight_pos ha c p x)) F

end GiantVortex.IntervalGaussian
end
