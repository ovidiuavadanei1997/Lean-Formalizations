/- Copyright (c) 2026. All rights reserved. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary numerical estimates for the true-overlap symbol. -/

public section
namespace GiantVortex.RadialTrueOverlap
theorem abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

theorem inverse_scaled {K η p : ℝ} (hη : 0 < η) (hp : 0 < p)
    (h : η ≤ K * p) : 1 / p ≤ K * (1 / η) := by
  apply (div_le_iff₀ hp).2
  nlinarith only [h, (div_mul_cancel₀ (1 : ℝ) hη.ne'), mul_le_mul_of_nonneg_left h (le_of_lt (one_div_pos.mpr hη))]

theorem positive_slope {K b : ℝ} (hK : 0 < K) (hb : 1 ≤ K * b) : 0 < b := by
  by_contra h
  have hh : K * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (le_of_not_gt h)
  linarith only [hb, hh]

theorem cubic_weight_le_rough {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 3 + v ≤ u + v := by
  exact add_le_add (pow_le_of_le_one hu hu1 (by decide : 3 ≠ 0)) le_rfl

theorem square_gap_identity {p Γ β r : ℝ}
    (h : p ^ 2 = Γ ^ 2 - β - 1 / (4 * r ^ 2)) :
    (Γ - p) * (p + Γ) = β + 1 / (4 * r ^ 2) := by
  nlinarith only [h]

theorem sharp_value_identity {p Γ β r x : ℝ}
    (hs : p ^ 2 = Γ ^ 2 - β - 1 / (4 * r ^ 2))
    (hx : x ≠ 0) (hpΓ : p + Γ ≠ 0) (hr : r ≠ 0) :
    p - (x - β / (2 * x)) = (Γ - x) +
      (β / 2 * (1 / x) * (1 / (p + Γ))) * (p + Γ - 2 * x) -
      (1 / 4 * (1 / r) ^ 2 * (1 / (p + Γ))) := by
  have hg := square_gap_identity hs
  field_simp at hg ⊢
  nlinarith only [congrArg (fun z : ℝ => z * x) hg]

theorem reciprocal_error_identity {p x β : ℝ} (hp : p ≠ 0) (hx : x ≠ 0) :
    1 / p - (1 / x + β / (2 * x ^ 3)) =
      (β / 2 * (1 / p) * (1 / x) ^ 3) * (x - p) -
      (p - (x - β / (2 * x))) * ((1 / p) * (1 / x)) := by
  field_simp
  ring

theorem first_error_identity {p p₁ Γ Γ₁ b β η r : ℝ}
    (hp : p ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) (hr : r ≠ 0)
    (h : p * p₁ = Γ * Γ₁ - 1 / (4 * r ^ 3)) :
    p₁ - (b + β / (2 * b * η ^ 2)) =
      (Γ * Γ₁) * (1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3))) +
      ((Γ - b * η) * Γ₁ + (b * η) * (Γ₁ - b)) *
        (1 / (b * η) + β / (2 * (b * η) ^ 3)) -
      (1 / 4 * (1 / p) * (1 / r) ^ 3) := by
  field_simp at h ⊢
  nlinarith only [congrArg (fun z : ℝ => z * (b ^ 3 * η ^ 3)) h]

theorem gap_bound {K η p Γ β r : ℝ} (hK : 0 ≤ K) (hη : 0 < η)
    (hp : 0 < p) (hpΓ : p ≤ Γ) (hr : 1 ≤ r) (hβ : β ≤ 4)
    (hscale : η ≤ K * p)
    (hs : p ^ 2 = Γ ^ 2 - β - 1 / (4 * r ^ 2)) :
    |p - Γ| ≤ 5 * K * (1 / η) := by
  have hsum : 0 < p + Γ := by linarith only [hp, hpΓ]
  have hrpos : 0 < r := by linarith only [hr]
  have hr2 : 1 / (4 * r ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith only [sq_nonneg (r - 1), hr])
  have heq : Γ - p = (β + 1 / (4 * r ^ 2)) / (p + Γ) := (eq_div_iff hsum.ne').2 (square_gap_identity hs)
  have hinv : 1 / (p + Γ) ≤ K * (1 / η) := inverse_scaled hη hsum (hscale.trans (mul_le_mul_of_nonneg_left (by linarith only [hp, hpΓ] : p ≤ p + Γ) hK))
  calc
    |p - Γ| = Γ - p := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpΓ)]
    _ = (β + 1 / (4 * r ^ 2)) * (1 / (p + Γ)) := by rw [heq]; ring
    _ ≤ 5 * (K * (1 / η)) := mul_le_mul (by linarith only [hβ, hr2]) hinv (by positivity) (by norm_num)
    _ = 5 * K * (1 / η) := by ring

end GiantVortex.RadialTrueOverlap
end
