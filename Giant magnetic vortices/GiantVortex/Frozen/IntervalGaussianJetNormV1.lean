module

public import GiantVortex.Frozen.IntervalJetNormV1
public import GiantVortex.IntervalGaussianWeightPositivity

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalGaussian

@[expose] def jetNorm {a b : ℝ} (ha : -1 < a) (c p : ℝ)
    (z : IntervalC1.Jet a b) : ℝ :=
  IntervalC1.jetNorm (weight ha c p) (derivativeWeight ha c p)
    (fun x => ne_of_gt (weight_pos ha c p x))
    (fun x => ne_of_gt (derivativeWeight_pos ha c p x)) z

end GiantVortex.IntervalGaussian
end
