module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorption of the terminal term located at twice the logarithmic window. -/

public section
namespace GiantVortex

theorem gaussian_terminal_absorption {R Λ η c : ℝ}
    (hR : 1 ≤ R) (hΛ : 0 ≤ Λ) (hΛR : Λ ≤ R)
    (hη : 0 ≤ η) (hηΛ : η ≤ Λ) (hc : 0 ≤ c)
    (hlog : Real.log R ≤ c * Λ ^ 2) :
    (1 + 2 * Λ) * Real.exp (-c * ((2 * Λ) ^ 2 - η ^ 2)) ≤ 3 / R := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hs := sq_le_sq₀ hη hΛ |>.mpr hηΛ
  have he : -c * ((2 * Λ) ^ 2 - η ^ 2) ≤ -(3 * Real.log R) := by
    have hh := mul_le_mul_of_nonneg_left hs hc
    nlinarith only [hh, hlog]
  have hexp : Real.exp (-(3 * Real.log R)) = 1 / R ^ 3 := by
    rw [Real.exp_neg]
    change (Real.exp ((3 : ℕ) * Real.log R))⁻¹ = 1 / R ^ 3
    rw [Real.exp_nat_mul, Real.exp_log hRpos]
    rw [one_div]
  have hbound := Real.exp_le_exp.mpr he
  rw [hexp] at hbound
  calc
    _ ≤ (3 * R) * (1 / R ^ 3) := mul_le_mul
      (by linarith only [hΛR, hR]) hbound (Real.exp_pos _).le (by positivity)
    _ = 3 / R ^ 2 := by field_simp
    _ ≤ 3 / R := div_le_div_of_nonneg_left (by norm_num) hRpos (by nlinarith only [hR])

end GiantVortex
end
