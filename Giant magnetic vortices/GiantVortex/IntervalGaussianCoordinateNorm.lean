module

public import GiantVortex.IntervalWeightedNorm
public import GiantVortex.IntervalGaussianWeightPositivity
public import GiantVortex.GaussianIntervalWeight

/-! Separate suprema for value and physical derivative are retained when
turning a common pointwise bound into the literal Gaussian jet norm. -/

public section
open Set
namespace GiantVortex.IntervalGaussian

theorem jetNorm_le_twice_of_coordinate_bound {K T c q A : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (z : IntervalC1.Jet K T)
    (hv : ∀ x, |IntervalC1.value z x| ≤
      A*weight (by linarith only [hK] : -1 < K) c q x)
    (hd : ∀ x, |IntervalC1.velocity z x| ≤
      A*weight (by linarith only [hK] : -1 < K) c q x) :
    jetNorm (by linarith only [hK] : -1 < K) c q z ≤ 2*A := by
  have hb := IntervalC1.jetNorm_le _ _ (weight_pos (by linarith only [hK]) c q)
    (derivativeWeight_pos (by linarith only [hK]) c q) z hA hA hv (fun x =>
      (hd x).trans (by
        change A*weight _ c q x ≤ A*((1+(x:ℝ))*weight _ c q x)
        have hh := mul_le_mul_of_nonneg_right
          (show (1:ℝ) ≤ 1+(x:ℝ) by linarith only [hK,show K ≤ (x:ℝ) from x.property.1])
          (mul_nonneg hA (weight_pos (by linarith only [hK]) c q x).le)
        simpa only [one_mul,mul_assoc,mul_left_comm] using hh))
  exact hb.trans_eq (by ring)

end GiantVortex.IntervalGaussian
end
