module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Coefficients for the regular series solving
`t F'' + (n + 1) F' = (a + b * t) F`, with `F(0) = 1`. -/

public section
namespace GiantVortex.RadialFrobenius

@[expose] noncomputable def coefficient (n : ℕ) (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a / (n + 1)
  | k + 2 =>
    (a * coefficient n a b (k + 1) + b * coefficient n a b k) /
      (((k : ℝ) + 2) * ((n : ℝ) + k + 2))

theorem coefficient_zero (n : ℕ) (a b : ℝ) : coefficient n a b 0 = 1 := rfl

theorem coefficient_one (n : ℕ) (a b : ℝ) : coefficient n a b 1 = a / (n + 1) := rfl

theorem coefficient_add_two (n k : ℕ) (a b : ℝ) :
    coefficient n a b (k + 2) =
      (a * coefficient n a b (k + 1) + b * coefficient n a b k) /
        (((k : ℝ) + 2) * ((n : ℝ) + k + 2)) := rfl

theorem coefficient_factorial_step (n k : ℕ) (a b : ℝ) :
    |coefficient n a b (k + 2)| * ((k + 2).factorial : ℝ) =
      |a * coefficient n a b (k + 1) + b * coefficient n a b k| *
        ((k + 1).factorial : ℝ) / ((n : ℝ) + k + 2) := by
  rw [coefficient_add_two, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2) * ((n : ℝ) + k + 2))]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

end GiantVortex.RadialFrobenius
end
