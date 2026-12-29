module

public import GiantVortex.GaussianIntervalWeightComparison
import Mathlib.Tactic.Linarith

/-! Decreasing the Gaussian decay rate enlarges the weights on the same
intrinsic interval carrier. This comparison alone does not transfer a
weighted operator estimate to a new source norm. -/

public section
open Set
namespace GiantVortex.IntervalGaussian

theorem weight_antitone_rate {K T c d : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (p : ℝ) (hcd : c ≤ d) (x : Icc K T) :
    weight ha d p x ≤ weight ha c p x := by
  change (1 + (x : ℝ)) ^ p * Real.exp (-d * ((x : ℝ) ^ 2 - K ^ 2)) ≤
    (1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2))
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith only [ha, x.property.1]) p)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcd)
    (sub_nonneg.mpr (pow_le_pow_left₀ hK x.property.1 2)))

theorem derivativeWeight_antitone_rate {K T c d : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (p : ℝ) (hcd : c ≤ d) (x : Icc K T) :
    derivativeWeight ha d p x ≤ derivativeWeight ha c p x :=
  mul_le_mul_of_nonneg_left (weight_antitone_rate ha hK p hcd x)
    (add_nonneg zero_le_one (hK.trans x.property.1))

theorem sourceNorm_mono_rate {K T c d : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (p : ℝ) (hcd : c ≤ d) (F : C(Icc K T, ℝ)) :
    sourceNorm ha c p F ≤ sourceNorm ha d p F :=
  IntervalC1.sourceNorm_mono_weight (derivativeWeight ha d p) (derivativeWeight ha c p)
    (derivativeWeight_pos ha d p) (derivativeWeight_pos ha c p)
    (derivativeWeight_antitone_rate ha hK p hcd) F

theorem jetNorm_mono_rate {K T c d : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (p : ℝ) (hcd : c ≤ d) (z : IntervalC1.Jet K T) :
    jetNorm ha c p z ≤ jetNorm ha d p z :=
  IntervalC1.jetNorm_mono_weights (weight ha d p) (derivativeWeight ha d p)
    (weight ha c p) (derivativeWeight ha c p) (weight_pos ha d p)
    (derivativeWeight_pos ha d p) (weight_pos ha c p) (derivativeWeight_pos ha c p)
    (weight_antitone_rate ha hK p hcd) (derivativeWeight_antitone_rate ha hK p hcd) z

end GiantVortex.IntervalGaussian
end
