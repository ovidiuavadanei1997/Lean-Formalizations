module

public import GiantVortex.RadialFrobeniusCoefficients
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factorial majorants for the regular Frobenius series. -/

public section
namespace GiantVortex.RadialFrobenius

theorem coefficient_mul_factorial_le (n : ℕ) (a b M : ℝ)
    (hM : 1 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) (k : ℕ) :
    |coefficient n a b k| * (k.factorial : ℝ) ≤ M ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num only [coefficient_zero, Nat.factorial_zero, Nat.cast_one,
      abs_one, mul_one, pow_zero]
  | one =>
    simp only [coefficient_one, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity),
      Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    exact (div_le_self (abs_nonneg a) (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans ha
  | more k hk hk1 =>
    rw [coefficient_factorial_step, div_le_iff₀ (by positivity : (0 : ℝ) < n + k + 2)]
    apply (mul_le_mul_of_nonneg_right
      (abs_add_le (a * coefficient n a b (k + 1)) (b * coefficient n a b k))
      (Nat.cast_nonneg (k + 1).factorial)).trans
    rw [add_mul, abs_mul, abs_mul, mul_assoc, mul_assoc]
    have hk' : |coefficient n a b k| * ((k + 1).factorial : ℝ) ≤
        ((k : ℝ) + 1) * M ^ k := by
      simpa only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_left_comm] using
        mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ k + 1)
    apply (add_le_add
      (mul_le_mul ha hk1 (by positivity) (zero_le_one.trans hM))
      (mul_le_mul hb hk' (by positivity) (zero_le_one.trans hM))).trans
    have hfactor : M + (k : ℝ) + 1 ≤ M * ((n : ℝ) + k + 2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hM)
        (show (0 : ℝ) ≤ k + 1 by positivity),
        mul_nonneg (zero_le_one.trans hM) (Nat.cast_nonneg n)]
    convert mul_le_mul_of_nonneg_left hfactor
      (pow_nonneg (zero_le_one.trans hM) (k + 1)) using 1
    all_goals ring

theorem abs_coefficient_le (n : ℕ) (a b M : ℝ)
    (hM : 1 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) (k : ℕ) :
    |coefficient n a b k| ≤ M ^ k / (k.factorial : ℝ) := by
  exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr
    (coefficient_mul_factorial_le n a b M hM ha hb k)

end GiantVortex.RadialFrobenius
end
