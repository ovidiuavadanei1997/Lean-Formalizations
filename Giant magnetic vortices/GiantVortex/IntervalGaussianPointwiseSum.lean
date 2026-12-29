module

public import GiantVortex.IntervalWeightedNorm
public import GiantVortex.GaussianIntervalWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A value/derivative pointwise sum is bounded by the exact sum of its two
weighted suprema, without replacing that norm by a supremum of sums. -/

public section
open Set
namespace GiantVortex.IntervalGaussian

theorem pointwise_sum_le {K T c p : ℝ} (ha : -1 < K) (z : IntervalC1.Jet K T)
    (x : Icc K T) :
    |IntervalC1.value z x|+(1+(x:ℝ))⁻¹*|IntervalC1.velocity z x| ≤
      jetNorm ha c p z*weight ha c p x := by
  have hbase : 0 < 1+(x:ℝ) := by linarith only [ha,x.property.1]
  have hv := IntervalC1.abs_le_sourceNorm_mul (weight ha c p) (weight_pos ha c p)
    (IntervalC1.value z) x
  have hd := IntervalC1.abs_le_sourceNorm_mul (derivativeWeight ha c p)
    (derivativeWeight_pos ha c p) (IntervalC1.velocity z) x
  have hj := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hbase.le)
  have hj' : (1+(x:ℝ))⁻¹*|IntervalC1.velocity z x| ≤
      IntervalC1.sourceNorm (derivativeWeight ha c p)
        (fun y => (derivativeWeight_pos ha c p y).ne') (IntervalC1.velocity z)*weight ha c p x := by
    apply hj.trans_eq
    change (1+(x:ℝ))⁻¹*(_*((1+(x:ℝ))*weight ha c p x)) = _
    field_simp [hbase.ne']
  exact (add_le_add hv hj').trans_eq (by rw [← add_mul]; rfl)

end GiantVortex.IntervalGaussian
end
