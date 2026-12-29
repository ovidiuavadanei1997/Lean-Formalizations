module

public import GiantVortex.RadialFiniteWeberReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Finite-radius error terms in the cancelled second-symbol formula. -/

public section
namespace GiantVortex.RadialTrueOverlap
theorem second_radius_power {r R : ℝ} (hr : 1 ≤ r) (hR : 0 < R)
    (hcomp : R ≤ 2 * r) (n : ℕ) : 1 / r ^ (n + 1) ≤ 2 / R := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpow : r ≤ r ^ (n + 1) := by simpa only [pow_one] using pow_le_pow_right₀ hr (Nat.le_add_left 1 n)
  apply (div_le_div_iff₀ (pow_pos hr0 (n + 1)) hR).mpr
  nlinarith only [hpow, hcomp]

theorem second_radius_monomial {a C c r R p : ℝ}
    (hr : 1 ≤ r) (hR : 0 < R) (hcomp : R ≤ 2 * r)
    (hp : 1 ≤ p) (hc : 1 ≤ c) (ha : |a| ≤ C) (n m : ℕ) :
    |a / (c * r ^ (n + 1) * p ^ m)| ≤ (2 * C) * (1 / R) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hC : 0 ≤ C := (abs_nonneg a).trans ha
  have hcInv : 1 / c ≤ (1 : ℝ) := by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hc
  have hpInv : 1 / p ^ m ≤ (1 : ℝ) := by simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp (n := m))
  have hrInv := second_radius_power hr hR hcomp n
  have hden : 0 < c * r ^ (n + 1) * p ^ m := by positivity
  rw [abs_div, abs_of_pos hden]
  calc |a| / (c * r ^ (n + 1) * p ^ m) = |a| * (1 / c) * (1 / r ^ (n + 1)) * (1 / p ^ m) := by field_simp
       _ ≤ C * 1 * (2 / R) * 1 := by gcongr
       _ = (2 * C) * (1 / R) := by ring

theorem second_cancelled_error_identity {η r b p p₂ Γ Γ₁ Γ₂ β : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hb : 0 < b) (hp : 0 < p)
    (hcancel : p₂ = Γ * Γ₂ / p - (β + 1 / (4 * r ^ 2)) * Γ₁ ^ 2 / p ^ 3 +
      Γ * Γ₁ / (2 * r ^ 3 * p ^ 3) - 1 / (16 * r ^ 6 * p ^ 3) -
        3 / (4 * r ^ 4 * p)) :
    p₂ + β / (b * η ^ 3) = Γ * Γ₂ / p -
      β * (Γ₁ ^ 2 / p ^ 3 - b ^ 2 / (b * η) ^ 3) -
      Γ₁ ^ 2 / (4 * r ^ 2 * p ^ 3) +
      (Γ / p * Γ₁) / (2 * r ^ 3 * p ^ 2) -
      1 / (16 * r ^ 6 * p ^ 3) - 3 / (4 * r ^ 4 * p) := by
  rw [hcancel]
  field_simp
  ring

end GiantVortex.RadialTrueOverlap
end
