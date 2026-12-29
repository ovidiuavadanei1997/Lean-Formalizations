module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Squared polynomial-Gaussian bounds for scalar graph components. -/

public section
namespace GiantVortex.IntervalCalculus

theorem scalar_gaussian_sq_le {x A c f : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A)
    (hf : |f| ≤ A * (1 + x) ^ 2 * Real.exp (-c * x ^ 2)) :
    f ^ 2 ≤ 16 * A ^ 2 * x ^ 4 * Real.exp (-(2 * c) * x ^ 2) := by
  have hs := (sq_le_sq₀ (abs_nonneg f)
    (mul_nonneg (mul_nonneg hA (sq_nonneg _)) (Real.exp_pos _).le)).mpr hf
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 + x by linarith only [hx])
    (show 1 + x ≤ 2 * x by linarith only [hx]) 4
  have he : Real.exp (-c * x ^ 2) ^ 2 = Real.exp (-(2 * c) * x ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [sq_abs, mul_pow, ← pow_mul, he] at hs
  exact hs.trans (by
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (sq_nonneg A)) (Real.exp_pos (-(2 * c) * x ^ 2)).le using 1
    ring)

theorem scalar_gaussian_pair_sq_le {x A c f g : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A)
    (hf : |f| ≤ A * (1 + x) ^ 2 * Real.exp (-c * x ^ 2))
    (hg : |g| ≤ A * (1 + x) ^ 2 * Real.exp (-c * x ^ 2)) :
    f ^ 2 + g ^ 2 ≤ 32 * A ^ 2 * x ^ 4 * Real.exp (-(2 * c) * x ^ 2) := by
  have h := add_le_add (scalar_gaussian_sq_le hx hA hf) (scalar_gaussian_sq_le hx hA hg)
  nlinarith only [h]

end GiantVortex.IntervalCalculus
end
