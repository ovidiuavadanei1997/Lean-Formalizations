module

public import GiantVortex.IntervalWeightedNormAlgebra

/-! Pointwise value bounds in the interval's literal weighted sum norm. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem abs_value_le_jetNorm {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, 0 < w0 x) (h1 : ∀ x, w1 x ≠ 0) (z : Jet a b) (x : Icc a b) :
    |value z x| ≤ jetNorm w0 w1 (fun y => (h0 y).ne') h1 z * w0 x := by
  exact (abs_le_sourceNorm_mul w0 h0 (value z) x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sourceNorm_nonneg w1 h1 (velocity z))) (h0 x).le)

end GiantVortex.IntervalC1
end
