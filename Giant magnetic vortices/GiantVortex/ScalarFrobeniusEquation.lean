module

public import GiantVortex.ScalarPowerSeriesDerivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Recovering a scalar differential equation from a convergent Frobenius recurrence. -/

public section
open scoped ENNReal
namespace GiantVortex.ScalarPowerSeries

theorem frobenius_equation {f : ℝ → ℝ} {c : ℕ → ℝ} (n : ℕ) (a b : ℝ)
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 ⊤)
    (hzero : ((n : ℝ) + 1) * c 1 = a * c 0)
    (hstep : ∀ k : ℕ, ((k : ℝ) + 2) * ((n : ℝ) + k + 2) * c (k + 2) =
      a * c (k + 1) + b * c k) (x : ℝ) :
    x * deriv (deriv f) x + ((n : ℝ) + 1) * deriv f x = (a + b * x) * f x := by
  have hleft := ((hasSum_of_entire (hasFPowerSeries_deriv
    (hasFPowerSeries_deriv h)) x).mul_left x).add
    ((hasSum_succ_of_entire (hasFPowerSeries_deriv h) x).mul_left ((n : ℝ) + 1))
  have hright := ((hasSum_succ_of_entire h x).mul_left a).add
    ((hasSum_of_entire h x).mul_left (b * x))
  have hsame : HasSum
      (fun k => a * (c (k + 1) * x ^ (k + 1)) + b * x * (c k * x ^ k))
      (x * deriv (deriv f) x + ((n : ℝ) + 1) * (deriv f x - c 1)) := by
    convert hleft using 1
    · funext k
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc]
      calc
        _ = (a * c (k + 1) + b * c k) * x ^ (k + 1) := by ring
        _ = (((k : ℝ) + 2) * ((n : ℝ) + k + 2) * c (k + 2)) *
            x ^ (k + 1) := by rw [hstep]
        _ = _ := by ring
    · simp only [Nat.cast_zero, zero_add, one_mul]
  have heq := hsame.unique hright
  nlinarith only [heq, hzero]

end GiantVortex.ScalarPowerSeries
end
