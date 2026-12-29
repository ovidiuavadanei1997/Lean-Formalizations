module

public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The deep-core exponential estimate absorbs the power required by the
magnetic Volterra kernel, with constants fixed before the radius. -/

public section
namespace GiantVortex.RadialCore

theorem exists_scaled_deep_core_bound {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ D > 0, ∀ R : ℝ, 2 ≤ R → ∀ I : ℝ,
      I ≤ (3 / 2) * A * R * Real.exp (-c * R ^ 2 / 4) → R ^ 3 * I ≤ D := by
  let K : ℝ := Real.exp (c / 4) * (Nat.factorial 4 : ℝ) / (c / 4) ^ 4
  have hc4 : 0 < c / 4 := div_pos hc (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(3 / 2) * A * K, mul_pos (mul_pos (by norm_num) hA) hK, ?_⟩
  intro R hR I hI
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 2).trans hR
  have hpow : R ^ 4 ≤ Real.sqrt (1 + R ^ 2) ^ 4 :=
    pow_le_pow_left₀ hR0 (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg R])) 4
  have hbound : R ^ 4 * Real.exp (-(c / 4) * R ^ 2) ≤ K :=
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
      (GaussianPolynomialAbsorption.sqrt_polynomial_mul_gaussian_le 4 hc4 R)
  calc
    R ^ 3 * I ≤ R ^ 3 * ((3 / 2) * A * R * Real.exp (-c * R ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_left hI (pow_nonneg hR0 3)
    _ = ((3 / 2) * A) * (R ^ 4 * Real.exp (-(c / 4) * R ^ 2)) := by
      rw [show -c * R ^ 2 / 4 = -(c / 4) * R ^ 2 by ring]
      ring
    _ ≤ (3 / 2) * A * K :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (by norm_num) hA.le)

end GiantVortex.RadialCore
end
