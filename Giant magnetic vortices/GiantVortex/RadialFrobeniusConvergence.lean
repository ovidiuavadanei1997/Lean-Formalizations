module

public import GiantVortex.RadialFrobeniusBounds
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute convergence of the regular Frobenius series at every real point. -/

public section
namespace GiantVortex.RadialFrobenius

theorem summable_norm_coefficient_mul_pow (n : ℕ) (a b x : ℝ) :
    Summable (fun k => ‖coefficient n a b k * x ^ k‖) := by
  apply Summable.of_norm_bounded
    (Real.summable_pow_div_factorial ((1 + |a| + |b|) * |x|))
  intro k
  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_coefficient_le n a b (1 + |a| + |b|)
      (by linarith only [abs_nonneg a, abs_nonneg b])
      (by linarith only [abs_nonneg b]) (by linarith only [abs_nonneg a]) k)
    (pow_nonneg (abs_nonneg x) k)

theorem summable_coefficient_mul_pow (n : ℕ) (a b x : ℝ) :
    Summable (fun k => coefficient n a b k * x ^ k) :=
  (summable_norm_coefficient_mul_pow n a b x).of_norm

end GiantVortex.RadialFrobenius
end
