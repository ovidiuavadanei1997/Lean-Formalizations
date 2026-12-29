module

public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Only quadratic Gaussian absorption is needed for the finite-frame weighted norm. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem quadratic_gaussian_bounds {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 1 ≤ η) :
    Real.exp (-c * η ^ 2) ≤ 1 ∧
    η ^ 2 * Real.exp (-c * η ^ 2) ≤ Real.exp c * 2 / c ^ 2 ∧
    η * (1 + η) * Real.exp (-c * η ^ 2) ≤ 2 * (Real.exp c * 2 / c ^ 2) := by
  have he : Real.exp (-c * η ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg η, hc])
  have h := GaussianPolynomialAbsorption.sqrt_polynomial_mul_gaussian_le 2 hc η
  norm_num only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + η ^ 2), Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] at h
  have he₀ : 0 ≤ Real.exp (-c * η ^ 2) := (Real.exp_pos _).le
  have h₂ : η ^ 2 * Real.exp (-c * η ^ 2) ≤ Real.exp c * 2 / c ^ 2 := by nlinarith only [h, he₀]
  have hηsq : η ≤ η ^ 2 := by nlinarith only [hη]
  have hmul := mul_le_mul_of_nonneg_right hηsq he₀
  exact ⟨he, h₂, by nlinarith only [hmul, h₂]⟩

end GiantVortex.RadialFiniteWeber
end
