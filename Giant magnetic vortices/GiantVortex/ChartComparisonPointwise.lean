module

public import GiantVortex.IntervalGaussianPointwiseSum
public import GiantVortex.GaussianComparisonWeightAbsorption

/-! Removing the two comparison polynomial powers costs only the fixed
factor (1+K)^2 after halving the common Gaussian rate. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem comparison_norm_implies_pointwise {K T c p A R : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : 2 ≤ c*K^2) (hA : 0 ≤ A) (hR : 0 < R)
    (z : IntervalC1.Jet K T)
    (hn : IntervalGaussian.jetNorm (by linarith only [hK] : -1 < K) c (p+2) z ≤ A/R) :
    ∀ x : Icc K T,
      |IntervalC1.value z x|+(1+(x:ℝ))⁻¹*|IntervalC1.velocity z x| ≤
        (A*(1+K)^2)/R*IntervalGaussian.weight (by linarith only [hK] : -1 < K) (c/2) p x := by
  intro x
  have hh := (IntervalGaussian.pointwise_sum_le (by linarith only [hK]) z x).trans
    (mul_le_mul_of_nonneg_right hn (IntervalGaussian.weight_pos (by linarith only [hK]) c (p+2) x).le)
  have hw := mul_le_mul_of_nonneg_left (comparison_weight_le_slower_original (p := p) hK hc hcut x.property.1)
    (div_nonneg hA hR.le)
  exact hh.trans (hw.trans_eq (by
    change A/R*((1+K)^2*((1+(x:ℝ))^p*Real.exp (-(c/2)*((x:ℝ)^2-K^2)))) =
      (A*(1+K)^2)/R*((1+(x:ℝ))^p*Real.exp (-(c/2)*((x:ℝ)^2-K^2)))
    ring))

end GiantVortex.NonlinearLeft
end
