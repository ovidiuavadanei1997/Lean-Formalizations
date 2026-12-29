module

public import GiantVortex.RadialFiniteWeberReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Numeric first-symbol control from the differentiated square identity. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem first_symbol_bound {r p p₁ Γ Γ₁ K : ℝ}
    (hr : 1 ≤ r) (hp : 1 ≤ p) (hΓ : 0 ≤ Γ) (hΓp : Γ ≤ 2 * p)
    (hK : 0 ≤ K) (hΓ₁ : |Γ₁| ≤ K)
    (hfirst : p * p₁ = Γ * Γ₁ - 1 / (4 * r ^ 3)) :
    |p₁| ≤ 2 * K + 1 := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hr₃ : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ hr
  have hden : (1 : ℝ) ≤ 4 * r ^ 3 := by linarith only [hr₃]
  have hA : 1 / (4 * r ^ 3) ≤ (1 : ℝ) := by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hden
  have hA₀ : 0 < 1 / (4 * r ^ 3) := by positivity
  have habs := abs_sub (Γ * Γ₁) (1 / (4 * r ^ 3))
  rw [← hfirst, abs_mul, abs_of_pos hp₀, abs_mul, abs_of_nonneg hΓ, abs_of_pos hA₀] at habs
  have hmul₁ := mul_le_mul_of_nonneg_left hΓ₁ hΓ
  have hmul₂ := mul_le_mul_of_nonneg_right hΓp hK
  apply (mul_le_mul_iff_left₀ hp₀).mp
  nlinarith only [habs, hmul₁, hmul₂, hA, hp]

theorem normalized_first_symbol_bound {L η p p₁ K B : ℝ}
    (hL : 0 < L) (hp : 0 < p) (hLη : L ≤ η) (hscale : η ≤ K * p)
    (hB : 0 ≤ B) (hp₁ : |p₁| ≤ B) :
    |p₁| / p ^ 2 ≤ B * K ^ 2 / L ^ 2 := by
  have hrec := reciprocal_power_le hL hp (hLη.trans hscale) 2
  have hmul := mul_le_mul_of_nonneg_left hrec hB
  have hbound : B / p ^ 2 ≤ B * K ^ 2 / L ^ 2 := by simpa only [mul_one_div, ← mul_div_assoc, mul_one] using hmul
  exact (div_le_div_of_nonneg_right hp₁ (sq_nonneg p)).trans hbound

end GiantVortex.RadialFiniteWeber
end
