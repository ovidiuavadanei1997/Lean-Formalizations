module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import GiantVortex.LogarithmicWindowExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary absorption of a polynomial loss while preserving the same
multiplicative constant in a squared Gaussian input and Gaussian output. -/

public section
namespace GiantVortex

theorem polynomial_gaussian_factor_identity {R T σ c : ℝ} (hR : 0 < R) :
    R ^ σ * (Real.exp (-c * T ^ 2)) ^ 2 =
      Real.exp (Real.log R * σ - 2 * c * T ^ 2) := by
  simp only [Real.rpow_def_of_pos hR, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

theorem radius_mul_gaussian_factor {R T σ c : ℝ} (hR : 0 < R) :
    R * Real.exp (Real.log R * σ - 2 * c * T ^ 2) =
      Real.exp ((σ + 1) * Real.log R - 2 * c * T ^ 2) := by
  conv_lhs => lhs; rw [← Real.exp_log hR]
  rw [← Real.exp_add]
  congr 1; ring

theorem polynomial_gaussian_absorption {R T σ c₀ c₁ C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hC₂ : C ^ 2 ≤ R)
    (he : (σ + 1) * Real.log R ≤ (2 * c₀ - c₁) * T ^ 2) :
    C * R ^ σ * (C * Real.exp (-c₀ * T ^ 2)) ^ 2 ≤ C * Real.exp (-c₁ * T ^ 2) := by
  have h₀ := mul_le_mul_of_nonneg_right hC₂
    (Real.exp_pos (Real.log R * σ - 2 * c₀ * T ^ 2)).le
  rw [radius_mul_gaussian_factor hR] at h₀
  have h₁ : Real.exp ((σ + 1) * Real.log R - 2 * c₀ * T ^ 2) ≤
      Real.exp (-c₁ * T ^ 2) := Real.exp_le_exp.mpr (by linarith only [he])
  have h₂ := mul_le_mul_of_nonneg_left (h₀.trans h₁) hC
  convert h₂ using 1
  rw [← polynomial_gaussian_factor_identity hR]
  ring

theorem logarithmic_polynomial_gaussian_absorption {R σ c₀ c₁ C A : ℝ}
    (hR : 1 ≤ R) (hσ : 0 ≤ σ) (hc₀ : 0 < c₀) (hc₁ : c₁ < c₀)
    (hC : 0 ≤ C) (hC₂ : C ^ 2 ≤ R)
    (hA : 1 + 1 / ((2 * c₀ - c₁) / (σ + 1)) ≤ A) :
    C * R ^ σ * (C * Real.exp (-c₀ * (A * Real.sqrt (Real.log R)) ^ 2)) ^ 2 ≤
      C * Real.exp (-c₁ * (A * Real.sqrt (Real.log R)) ^ 2) := by
  have hgap : 0 < (2 * c₀ - c₁) / (σ + 1) :=
    div_pos (by linarith only [hc₀, hc₁]) (by linarith only [hσ])
  have h := logarithmic_window_exponent_lower hgap hA hR
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hσ] : 0 < σ + 1),
    mul_comm (Real.log R) (σ + 1)] at h
  exact polynomial_gaussian_absorption (zero_lt_one.trans_le hR) hC hC₂ h

end GiantVortex
end
