module

public import GiantVortex.Frozen.IntervalGaussianDerivativeWeightV1
import Mathlib.Tactic.Linarith

/-! Positivity of the literal Gaussian interval weights. -/

public section
open Set
namespace GiantVortex.IntervalGaussian

theorem weight_pos {a b : ℝ} (ha : -1 < a) (c p : ℝ) (x : Icc a b) :
    0 < weight ha c p x := by
  exact mul_pos (Real.rpow_pos_of_pos
    (by linarith only [ha, x.property.1] : 0 < 1 + (x : ℝ)) p) (Real.exp_pos _)

theorem derivativeWeight_pos {a b : ℝ} (ha : -1 < a) (c p : ℝ)
    (x : Icc a b) : 0 < derivativeWeight ha c p x := by
  exact mul_pos (by linarith only [ha, x.property.1] : 0 < 1 + (x : ℝ))
    (weight_pos ha c p x)

end GiantVortex.IntervalGaussian
end
