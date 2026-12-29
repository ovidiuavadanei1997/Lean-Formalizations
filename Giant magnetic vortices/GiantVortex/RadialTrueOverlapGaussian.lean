/- Copyright (c) 2026. All rights reserved. -/
module

public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sixth-order Gaussian absorption for the actual sharp moving-core data. -/

public section
namespace GiantVortex.RadialTrueOverlap
/-- One coefficient absorbs all three sharp magnetic Gaussian remainders. -/
theorem exists_sharp_gaussian_bounds {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ η : ℝ, 1 ≤ η →
      Real.exp (-c * η ^ 2) / (1 + η) ≤ A / η ^ 3 ∧
      Real.exp (-c * η ^ 2) ≤ A / η ^ 4 ∧
      (1 + η) * Real.exp (-c * η ^ 2) ≤ A / η ^ 5 := by
  let B : ℝ := Real.exp c * ((6 : ℕ).factorial : ℝ) / c ^ 6
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * B + 1, by linarith only [hB], ?_⟩
  intro η hη
  have hη0 : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have he0 : 0 ≤ Real.exp (-c * η ^ 2) := (Real.exp_pos _).le
  have hηsqrt : η ≤ Real.sqrt (1 + η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hsix : η ^ 6 * Real.exp (-c * η ^ 2) ≤ B := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη0.le hηsqrt 6) he0).trans (GaussianPolynomialAbsorption.sqrt_polynomial_mul_gaussian_le 6 hc η)
  have hthree : η ^ 3 * Real.exp (-c * η ^ 2) ≤ B := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hη (by norm_num : 3 ≤ 6)) he0).trans hsix
  have hfour : η ^ 4 * Real.exp (-c * η ^ 2) ≤ B := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hη (by norm_num : 4 ≤ 6)) he0).trans hsix
  have hfive : η ^ 5 * Real.exp (-c * η ^ 2) ≤ B := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hη (by norm_num : 5 ≤ 6)) he0).trans hsix
  have hdiv : Real.exp (-c * η ^ 2) / (1 + η) ≤ Real.exp (-c * η ^ 2) := div_le_self he0 (by linarith only [hη])
  refine ⟨hdiv.trans ((le_div_iff₀ (pow_pos hη0 3)).mpr ?_), (le_div_iff₀ (pow_pos hη0 4)).mpr ?_, (le_div_iff₀ (pow_pos hη0 5)).mpr ?_⟩
  · nlinarith only [hthree, hB]
  · nlinarith only [hfour, hB]
  · nlinarith only [hfive, hsix]

end GiantVortex.RadialTrueOverlap
end
