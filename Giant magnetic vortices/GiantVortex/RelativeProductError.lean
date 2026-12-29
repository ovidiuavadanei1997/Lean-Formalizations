module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Elementary product and quotient estimates for relative errors near one. -/

public section
namespace GiantVortex.RelativeError

theorem product_error_le {u v a b : ℝ} (hv : |v| ≤ 2)
    (hu : |u - 1| ≤ a) (he : |v - 1| ≤ b) : |u * v - 1| ≤ 2 * a + b := by
  exact calc
    _ = |(u - 1) * v + (v - 1)| := congrArg abs (by ring)
    _ ≤ |u - 1| * |v| + |v - 1| := by simpa only [abs_mul] using abs_add_le ((u - 1) * v) (v - 1)
    _ ≤ a * 2 + b := add_le_add (mul_le_mul hu hv (abs_nonneg v)
      ((abs_nonneg (u - 1)).trans hu)) he
    _ = 2 * a + b := by ring

theorem quotient_error_le {t u a b : ℝ} (hu : (1 / 2 : ℝ) ≤ u)
    (ht : |t - 1| ≤ a) (he : |u - 1| ≤ b) : |t / u - 1| ≤ 2 * (a + b) := by
  have hu0 : 0 < u := by linarith only [hu]
  have hdiff : |t - u| ≤ a + b := calc
    _ = |(t - 1) - (u - 1)| := congrArg abs (by ring)
    _ ≤ |t - 1| + |u - 1| := abs_sub _ _
    _ ≤ _ := add_le_add ht he
  exact calc
    _ = |t - u| / u := by rw [show t / u - 1 = (t - u) / u by field_simp, abs_div, abs_of_pos hu0]
    _ ≤ (a + b) / u := div_le_div_of_nonneg_right hdiff hu0.le
    _ ≤ 2 * (a + b) := (div_le_iff₀ hu0).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hu ((abs_nonneg (t - u)).trans hdiff)])

end GiantVortex.RelativeError
end
