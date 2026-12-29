module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Numeric positivity and comparison for the literal square-root symbol. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem symbol_comparison {Γ β r : ℝ} (hΓ : 4 ≤ Γ)
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4) (hr : 1 ≤ r) :
    let p := Real.sqrt (Γ ^ 2 - β - 1 / (4 * r ^ 2))
    0 < p ∧ Γ / 2 ≤ p ∧ p ≤ Γ := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hΓ₀ : 0 < Γ := lt_of_lt_of_le (by norm_num) hΓ
  have hr₂ : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr
  have hA : 1 / (4 * r ^ 2) ≤ (1 : ℝ) / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hr₂])
  have hA₀ : 0 < 1 / (4 * r ^ 2) := by positivity
  have hΓ₂ : (16 : ℝ) ≤ Γ ^ 2 := by nlinarith only [sq_nonneg (Γ - 4), hΓ]
  have hq : Γ ^ 2 / 4 ≤ Γ ^ 2 - β - 1 / (4 * r ^ 2) := by linarith only [hΓ₂, hβ4, hA]
  have hq₀ : 0 < Γ ^ 2 - β - 1 / (4 * r ^ 2) := (div_pos (pow_pos hΓ₀ 2) (by norm_num)).trans_le hq
  have hlo : Γ / 2 ≤ Real.sqrt (Γ ^ 2 - β - 1 / (4 * r ^ 2)) := Real.le_sqrt_of_sq_le (by nlinarith only [hq])
  have hhi : Real.sqrt (Γ ^ 2 - β - 1 / (4 * r ^ 2)) ≤ Γ := Real.sqrt_le_iff.mpr ⟨hΓ₀.le, by linarith only [hβ, hA₀]⟩
  exact ⟨Real.sqrt_pos.mpr hq₀, hlo, hhi⟩

theorem symbol_scale_transfer {η Γ p K : ℝ} (hΓ : 4 ≤ Γ)
    (hcomp : Γ / 2 ≤ p) (hK : 0 ≤ K) (hscale : η ≤ K * (Γ / 2)) :
    1 ≤ p ∧ 0 ≤ Γ ∧ Γ ≤ 2 * p ∧ η ≤ K * p := by
  have hp : 1 ≤ p := by linarith only [hΓ, hcomp]
  have hΓ₀ : 0 ≤ Γ := (by norm_num : (0 : ℝ) ≤ 4).trans hΓ
  have hΓp : Γ ≤ 2 * p := by linarith only [hcomp]
  exact ⟨hp, hΓ₀, hΓp, hscale.trans (mul_le_mul_of_nonneg_left hcomp hK)⟩

end GiantVortex.RadialFiniteWeber
end
