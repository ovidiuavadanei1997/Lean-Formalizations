module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Coarse weighted consequences of the exact second-symbol cancellation. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem weighted_second_term_bounds {η r p Γ Γ₁ Γ₂ β K : ℝ}
    (hη : 0 < η) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hΓ : 0 ≤ Γ) (hΓp : Γ ≤ 2 * p) (hK : 0 ≤ K)
    (hscale : η ≤ K * p) (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hΓ₁ : |Γ₁| ≤ K) (hΓ₂ : η * |Γ₂| ≤ K) :
    η * |Γ * Γ₂ / p| ≤ 2 * K ∧
    η * |(β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 / p ^ 3| ≤ 5 * K ^ 3 ∧
    η * |Γ * Γ₁ / (2 * r ^ 3 * p ^ 3)| ≤ 2 * K ^ 2 ∧
    η * |1 / (16 * r ^ 6 * p ^ 3)| ≤ K ∧
    η * |3 / (4 * r ^ 4 * p)| ≤ 3 * K := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hratio : η / p ≤ K := (div_le_iff₀ hp₀).mpr hscale
  have hΓratio : Γ / p ≤ 2 := (div_le_iff₀ hp₀).mpr hΓp
  have hunit (k : ℕ) : 1 / p ^ k ≤ (1 : ℝ) := by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp)
  have hrunit (k : ℕ) : 1 / r ^ k ≤ (1 : ℝ) := by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hr)
  have hA₀ : 0 ≤ β + 1 / (4 * r ^ 2) := by positivity
  have hden : (1 : ℝ) ≤ 4 * r ^ 2 := by nlinarith only [one_le_pow₀ hr (n := 2)]
  have hcorr : 1 / (4 * r ^ 2) ≤ (1 : ℝ) := by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hden
  have hA : β + 1 / (4 * r ^ 2) ≤ 5 := by linarith only [hcorr, hβ4]
  have hΓsq : Γ₁ ^ 2 ≤ K ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Γ₁) hΓ₁ 2
  have ht₁ := mul_le_mul hΓratio hΓ₂ (mul_nonneg hη.le (abs_nonneg Γ₂)) (by norm_num : (0 : ℝ) ≤ 2)
  have he₁ : η * |Γ * Γ₂ / p| = Γ / p * (η * |Γ₂|) := by rw [abs_div, abs_mul, abs_of_nonneg hΓ, abs_of_pos hp₀]; ring
  refine ⟨he₁ ▸ ht₁, ?_⟩
  have ht₂ : η / p * (β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 * (1 / p ^ 2) ≤ K * 5 * K ^ 2 * 1 := by gcongr; exact hunit 2
  have he₂ : η * |(β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 / p ^ 3| = η / p * (β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 * (1 / p ^ 2) := by rw [abs_div, abs_mul, abs_of_nonneg hA₀, abs_of_nonneg (sq_nonneg Γ₁), abs_of_pos (pow_pos hp₀ 3)]; field_simp
  have hbound₂ : η * |(β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 / p ^ 3| ≤ 5 * K ^ 3 := by rw [he₂]; nlinarith only [ht₂]
  refine ⟨hbound₂, ?_⟩
  have ht₃ : (Γ / p) * (η / p) * |Γ₁| * (1 / p) * (1 / r ^ 3) ≤ 2 * K * K * 1 * 1 := by gcongr <;> first | simpa only [pow_one] using hunit 1 | exact hrunit 3
  have he₃ : η * |Γ * Γ₁ / (2 * r ^ 3 * p ^ 3)| = ((Γ / p) * (η / p) * |Γ₁| * (1 / p) * (1 / r ^ 3)) / 2 := by rw [abs_div, abs_mul, abs_of_nonneg hΓ, abs_of_pos (by positivity : 0 < 2 * r ^ 3 * p ^ 3)]; field_simp
  have hbound₃ : η * |Γ * Γ₁ / (2 * r ^ 3 * p ^ 3)| ≤ 2 * K ^ 2 := by rw [he₃]; nlinarith only [ht₃, sq_nonneg K]
  refine ⟨hbound₃, ?_⟩
  have ht₄ : (η / p) * (1 / p ^ 2) * (1 / r ^ 6) ≤ K * 1 * 1 := by gcongr <;> first | exact hunit 2 | exact hrunit 6
  have he₄ : η * |1 / (16 * r ^ 6 * p ^ 3)| = ((η / p) * (1 / p ^ 2) * (1 / r ^ 6)) / 16 := by rw [abs_of_pos (by positivity : 0 < 1 / (16 * r ^ 6 * p ^ 3))]; field_simp
  have hbound₄ : η * |1 / (16 * r ^ 6 * p ^ 3)| ≤ K := by rw [he₄]; nlinarith only [ht₄, hK]
  refine ⟨hbound₄, ?_⟩
  have ht₅ : (η / p) * (1 / r ^ 4) ≤ K * 1 := by gcongr; exact hrunit 4
  have he₅ : η * |3 / (4 * r ^ 4 * p)| = 3 / 4 * ((η / p) * (1 / r ^ 4)) := by rw [abs_of_pos (by positivity : 0 < 3 / (4 * r ^ 4 * p))]; field_simp
  rw [he₅]
  nlinarith only [ht₅, hK]

theorem weighted_second_symbol_bound {η r p p₂ Γ Γ₁ Γ₂ β K : ℝ}
    (hη : 0 < η) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hΓ : 0 ≤ Γ) (hΓp : Γ ≤ 2 * p) (hK : 0 ≤ K)
    (hscale : η ≤ K * p) (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hΓ₁ : |Γ₁| ≤ K) (hΓ₂ : η * |Γ₂| ≤ K)
    (hcancel : p₂ = Γ * Γ₂ / p - (β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 / p ^ 3 +
      Γ * Γ₁ / (2 * r ^ 3 * p ^ 3) - 1 / (16 * r ^ 6 * p ^ 3) -
        3 / (4 * r ^ 4 * p)) :
    η * |p₂| ≤ 6 * K + 5 * K ^ 3 + 2 * K ^ 2 := by
  obtain ⟨ht₁, ht₂, ht₃, ht₄, ht₅⟩ := weighted_second_term_bounds hη hr hp hΓ hΓp hK hscale hβ hβ4 hΓ₁ hΓ₂
  have ht : |p₂| ≤ |Γ * Γ₂ / p| + |(β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 / p ^ 3| + |Γ * Γ₁ / (2 * r ^ 3 * p ^ 3)| + |1 / (16 * r ^ 6 * p ^ 3)| + |3 / (4 * r ^ 4 * p)| := by rw [hcancel]; exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)
  have hweighted := mul_le_mul_of_nonneg_left ht hη.le
  nlinarith only [hweighted, ht₁, ht₂, ht₃, ht₄, ht₅]

end GiantVortex.RadialFiniteWeber
end
