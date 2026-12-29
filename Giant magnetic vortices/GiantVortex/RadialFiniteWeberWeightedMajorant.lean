module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The three separate weighted symbol contributions before the error triangle bound. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem weighted_three_term_bound {η p p₁ p₂ Φ β K A B₁ B₂ : ℝ}
    (hη : 0 < η) (hp : 0 < p) (hscale : η ≤ K * p)
    (_hβ : 0 ≤ β) (hβ4 : β ≤ 4) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (_hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hΦ : η ^ 2 * Φ ^ 2 ≤ A) (hp₁ : |p₁| ≤ B₁) (hp₂ : η * |p₂| ≤ B₂) :
    β * Φ ^ 2 / p + p₁ ^ 2 / p ^ 3 + |p₂| / p ^ 2 ≤
      (4 * A * K + B₁ ^ 2 * K ^ 3 + B₂ * K ^ 2) / η ^ 3 := by
  have hu : η / p ≤ K := (div_le_iff₀ hp).mpr hscale
  have hp₁sq : p₁ ^ 2 ≤ B₁ ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p₁) hp₁ 2
  have ht₁ : β * (η ^ 2 * Φ ^ 2) * (η / p) ≤ 4 * A * K := by gcongr
  have ht₂ : (η / p) ^ 3 * p₁ ^ 2 ≤ K ^ 3 * B₁ ^ 2 := by gcongr
  have ht₃ : (η * |p₂|) * (η / p) ^ 2 ≤ B₂ * K ^ 2 := by gcongr
  apply (le_div_iff₀ (pow_pos hη 3)).mpr
  have he : (β * Φ ^ 2 / p + p₁ ^ 2 / p ^ 3 + |p₂| / p ^ 2) * η ^ 3 = β * (η ^ 2 * Φ ^ 2) * (η / p) + (η / p) ^ 3 * p₁ ^ 2 + (η * |p₂|) * (η / p) ^ 2 := by field_simp
  rw [he]
  nlinarith only [ht₁, ht₂, ht₃]

theorem error_le_three_terms {p p₁ p₂ Φ β : ℝ} (hp : 0 < p) (hβ : 0 ≤ β) :
    |β * Φ ^ 2 - (3 / 4 : ℝ) * p₁ ^ 2 / p ^ 2 + (1 / 2 : ℝ) * p₂ / p| / p ≤
      β * Φ ^ 2 / p + p₁ ^ 2 / p ^ 3 + |p₂| / p ^ 2 := by
  have htriangle := (abs_add_le (β * Φ ^ 2 - (3 / 4 : ℝ) * p₁ ^ 2 / p ^ 2) ((1 / 2 : ℝ) * p₂ / p)).trans (add_le_add (abs_sub _ _) le_rfl)
  rw [abs_of_nonneg (mul_nonneg hβ (sq_nonneg Φ)), abs_of_nonneg (by positivity : 0 ≤ (3 / 4 : ℝ) * p₁ ^ 2 / p ^ 2), abs_div, abs_mul, abs_of_pos hp] at htriangle
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htriangle
  have hnonneg₁ : 0 ≤ p₁ ^ 2 / p ^ 2 := by positivity
  have hnonneg₂ : 0 ≤ |p₂| / p := by positivity
  have he : (β * Φ ^ 2 / p + p₁ ^ 2 / p ^ 3 + |p₂| / p ^ 2) * p = β * Φ ^ 2 + p₁ ^ 2 / p ^ 2 + |p₂| / p := by field_simp
  apply (div_le_iff₀ hp).mpr
  rw [he]
  simp only [mul_div_assoc] at htriangle
  simp only [mul_div_assoc]
  linarith only [htriangle, hnonneg₁, hnonneg₂]

end GiantVortex.RadialFiniteWeber
end
