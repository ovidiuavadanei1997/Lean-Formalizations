module

public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.IntervalWeightedNormAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Norm triangles and terminal scale cancellation for the scalar comparison. -/

noncomputable section
public section
open Set
namespace GiantVortex.ScalarMixedComparisonAlgebra
open IntervalC1

theorem jetNorm_le_sub_add {K T : ℝ} (ha : -1 < K) (c p : ℝ) (z w : Jet K T) :
    IntervalGaussian.jetNorm ha c p z ≤
      IntervalGaussian.jetNorm ha c p (z - w) + IntervalGaussian.jetNorm ha c p w := by
  have hz : z = (z - w) + w := by abel
  exact (congrArg (IntervalGaussian.jetNorm ha c p) hz).le.trans
    (jetNorm_add_le (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p) _ _ (z - w) w)

theorem jetNorm_difference_triangle {K T : ℝ} (ha : -1 < K) (c p : ℝ)
    (z w u : Jet K T) :
    IntervalGaussian.jetNorm ha c p (z - u) ≤
      IntervalGaussian.jetNorm ha c p (z - w) + IntervalGaussian.jetNorm ha c p (w - u) := by
  have hz : z - u = (z - w) + (w - u) := by abel
  exact (congrArg (IntervalGaussian.jetNorm ha c p) hz).le.trans
    (jetNorm_add_le (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p) _ _ (z - w) (w - u))

/-- The terminal slope scale cancels the two powers in the rank-one estimate. -/
theorem terminal_scale_bound {H Q R T σ : ℝ} (hH : 0 ≤ H) (hT : 0 < 1 + T)
    (hσ : |σ| ≤ Q / R * (1 + T) ^ 2) :
    H * |σ| / (1 + T) ^ 2 ≤ H * Q / R := by
  apply (div_le_iff₀ (pow_pos hT 2)).2
  exact (mul_le_mul_of_nonneg_left hσ hH).trans_eq (by ring)

end GiantVortex.ScalarMixedComparisonAlgebra
end
