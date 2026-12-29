module

public import GiantVortex.Frozen.HalfLineGaussianDerivativeWeightV1
import Mathlib.Tactic.Linarith

/-! Positivity of the manuscript's Gaussian weights on the whole half-line. -/

public section
open Set
namespace GiantVortex.HalfLineGaussian

theorem weight_pos {a : ℝ} (ha : -1 < a) (c p : ℝ) (x : Ici a) :
    0 < weight ha c p x := by
  exact mul_pos (Real.rpow_pos_of_pos
    (by linarith only [ha, (show a ≤ (x : ℝ) from x.property)] : 0 < 1 + (x : ℝ)) p)
    (Real.exp_pos _)

theorem derivativeWeight_pos {a : ℝ} (ha : -1 < a) (c p : ℝ) (x : Ici a) :
    0 < derivativeWeight ha c p x := by
  exact mul_pos
    (by linarith only [ha, (show a ≤ (x : ℝ) from x.property)] : 0 < 1 + (x : ℝ))
    (weight_pos ha c p x)

end GiantVortex.HalfLineGaussian
end
