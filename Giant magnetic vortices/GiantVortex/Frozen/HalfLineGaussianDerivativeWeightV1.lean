module

public import GiantVortex.Frozen.HalfLineGaussianWeightV1

/-! Literal derivative weight on the closed half-line. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

@[expose] def derivativeWeight {a : ℝ} (ha : -1 < a) (c p : ℝ) : C(Ici a, ℝ) :=
  ⟨fun x => (1 + (x : ℝ)) * weight ha c p x,
    (continuous_const.add continuous_subtype_val).mul (weight ha c p).continuous⟩

end GiantVortex.HalfLineGaussian
end
