module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numeric bounds from the exact first and second limiting square identities. -/

public section
namespace GiantVortex.InterfaceWKB

theorem momentum_first_bound {p p₁ Γ Γ₁ K : ℝ} (hp : 0 < p)
    (hΓ : 0 ≤ Γ) (hΓp : Γ ≤ 2 * p) (hK : 0 ≤ K) (hΓ₁ : |Γ₁| ≤ K)
    (hfirst : p * p₁ = Γ * Γ₁) : |p₁| ≤ 2 * K := by
  have he : p * |p₁| = Γ * |Γ₁| := by
    simpa only [abs_mul, abs_of_pos hp, abs_of_nonneg hΓ] using congrArg abs hfirst
  exact (mul_le_mul_iff_right₀ hp).mp (calc
    p * |p₁| = Γ * |Γ₁| := he
    _ ≤ Γ * K := mul_le_mul_of_nonneg_left hΓ₁ hΓ
    _ ≤ (2 * p) * K := mul_le_mul_of_nonneg_right hΓp hK
    _ = p * (2 * K) := by ring)

theorem momentum_second_bound {η p p₁ p₂ Γ Γ₁ Γ₂ K B₁ B₂ B₃ : ℝ}
    (hη : 0 ≤ η) (hp : 0 < p) (hΓ : 0 ≤ Γ) (hΓp : Γ ≤ 2 * p)
    (hscale : η ≤ K * p) (hΓ₁ : |Γ₁| ≤ B₁) (hp₁ : |p₁| ≤ B₂)
    (hΓ₂ : η * |Γ₂| ≤ B₃)
    (hsecond : p * p₂ + p₁ ^ 2 = Γ₁ ^ 2 + Γ * Γ₂) :
    η * |p₂| ≤ (B₁ ^ 2 + B₂ ^ 2) * K + 2 * B₃ := by
  have hbase : p * |p₂| ≤ Γ₁ ^ 2 + Γ * |Γ₂| + p₁ ^ 2 := by
    calc
      p * |p₂| = |p * p₂| := by rw [abs_mul, abs_of_pos hp]
      _ = |Γ₁ ^ 2 + Γ * Γ₂ - p₁ ^ 2| := congrArg abs (eq_sub_of_add_eq hsecond)
      _ ≤ |Γ₁ ^ 2 + Γ * Γ₂| + |p₁ ^ 2| := abs_sub _ _
      _ ≤ (|Γ₁ ^ 2| + |Γ * Γ₂|) + |p₁ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ = Γ₁ ^ 2 + Γ * |Γ₂| + p₁ ^ 2 := by
        simp only [abs_of_nonneg (sq_nonneg Γ₁), abs_of_nonneg (sq_nonneg p₁), abs_mul, abs_of_nonneg hΓ]
  exact
    let hs₁ : Γ₁ ^ 2 ≤ B₁ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Γ₁) hΓ₁ 2
    let hs₂ : p₁ ^ 2 ≤ B₂ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p₁) hp₁ 2
    (mul_le_mul_iff_right₀ hp).mp (calc
      p * (η * |p₂|) = η * (p * |p₂|) := by ring
      _ ≤ η * (Γ₁ ^ 2 + Γ * |Γ₂| + p₁ ^ 2) := mul_le_mul_of_nonneg_left hbase hη
      _ ≤ η * (B₁ ^ 2 + Γ * |Γ₂| + B₂ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs₁ le_rfl) hs₂) hη
      _ = η * (B₁ ^ 2 + B₂ ^ 2) + Γ * (η * |Γ₂|) := by ring
      _ ≤ (K * p) * (B₁ ^ 2 + B₂ ^ 2) + (2 * p) * B₃ :=
        add_le_add (mul_le_mul_of_nonneg_right hscale (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_le_mul hΓp hΓ₂ (mul_nonneg hη (abs_nonneg Γ₂)) (mul_nonneg zero_le_two hp.le))
      _ = p * ((B₁ ^ 2 + B₂ ^ 2) * K + 2 * B₃) := by ring)

end GiantVortex.InterfaceWKB
end
