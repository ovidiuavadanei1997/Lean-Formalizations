/- Copyright (c) 2026. All rights reserved. -/
module

public import GiantVortex.RadialTrueOverlapReciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp first derivative derived through the reciprocal expansion. -/

public section
namespace GiantVortex.RadialTrueOverlap
theorem mul_normalized_weight {t u v : ℝ} (htu : t * u = 1) (m n : ℕ) :
    t * (u ^ (m + 1) + v * u ^ (n + 1)) = u ^ m + v * u ^ n := by
  calc
    _ = (t * u) * (u ^ m + v * u ^ n) := by simp only [pow_succ]; ring
    _ = u ^ m + v * u ^ n := by rw [htu, one_mul]

theorem first_normalized {K B η u v b β p p₁ Γ Γ₁ r : ℝ}
    (hK : 0 ≤ K) (hη : 0 < η) (hb : 0 < b)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hηu : η * u = 1)
    (hp : 0 < p) (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hpinv : 1 / p ≤ K * u) (hxinv : 1 / (b * η) ≤ K * u)
    (hrinv : 1 / r ≤ u) (hΓup : |Γ| ≤ 3 * K * η)
    (hxup : |b * η| ≤ K * η) (hΓ₁ : |Γ₁| ≤ K)
    (hΓerr : |Γ - b * η| ≤ K * (u ^ 3 + v))
    (hΓ₁err : |Γ₁ - b| ≤ K * (u ^ 4 + v * u))
    (hrec : |1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3))| ≤
      B * (u ^ 5 + v * u ^ 2))
    (hfirst : p * p₁ = Γ * Γ₁ - 1 / (4 * r ^ 3)) :
    |p₁ - (b + β / (2 * b * η ^ 2))| ≤
      (3 * K ^ 2 * B + 2 * K ^ 2 * (K + 2 * K ^ 3) + K) * (u ^ 4 + v * u) := by
  have hwrec : η * (u ^ 5 + v * u ^ 2) = u ^ 4 + v * u := by simpa only [pow_one] using mul_normalized_weight hηu 4 1
  have hwfirst : η * (u ^ 4 + v * u) = u ^ 3 + v := by simpa only [Nat.reduceAdd, pow_one, pow_zero, mul_one] using mul_normalized_weight (v := v) hηu 3 0
  have hprod : |Γ * Γ₁| ≤ 3 * K ^ 2 * η := by calc
    _ ≤ (3 * K * η) * K := abs_mul_bound hΓup hΓ₁
    _ = 3 * K ^ 2 * η := by ring
  have hnum : |(Γ - b * η) * Γ₁ + (b * η) * (Γ₁ - b)| ≤ 2 * K ^ 2 * (u ^ 3 + v) := by
    calc
      _ ≤ |(Γ - b * η) * Γ₁| + |(b * η) * (Γ₁ - b)| := abs_add_le _ _
      _ ≤ (K * (u ^ 3 + v)) * K + (K * η) * (K * (u ^ 4 + v * u)) := add_le_add (abs_mul_bound hΓerr hΓ₁) (abs_mul_bound hxup hΓ₁err)
      _ = K ^ 2 * (u ^ 3 + v) + K ^ 2 * (η * (u ^ 4 + v * u)) := by ring
      _ = 2 * K ^ 2 * (u ^ 3 + v) := by rw [hwfirst]; ring
  have hexp : |1 / (b * η) + β / (2 * (b * η) ^ 3)| ≤ (K + 2 * K ^ 3) * u := by
    calc
      _ = 1 / (b * η) + β / 2 * (1 / (b * η)) ^ 3 := by rw [abs_of_nonneg (by positivity)]; field_simp
      _ ≤ K * u + 2 * (K * u) ^ 3 := by gcongr; linarith only [hβ4]
      _ = K * u + 2 * K ^ 3 * u ^ 3 := by ring
      _ ≤ K * u + 2 * K ^ 3 * u := add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_of_le_one hu hu1 (by decide : 3 ≠ 0)) (by positivity))
      _ = (K + 2 * K ^ 3) * u := by ring
  have hrad : |1 / 4 * (1 / p) * (1 / r) ^ 3| ≤ K * u ^ 4 := by
    calc
      _ = 1 / 4 * (1 / p) * (1 / r) ^ 3 := abs_of_nonneg (by positivity)
      _ ≤ 1 * (K * u) * u ^ 3 := by gcongr; norm_num
      _ = K * u ^ 4 := by ring
  rw [first_error_identity hp.ne' hb.ne' hη.ne' hr.ne' hfirst]
  calc
    _ ≤ |(Γ * Γ₁) * (1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3)))| + |((Γ - b * η) * Γ₁ + (b * η) * (Γ₁ - b)) * (1 / (b * η) + β / (2 * (b * η) ^ 3))| + |1 / 4 * (1 / p) * (1 / r) ^ 3| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (3 * K ^ 2 * η) * (B * (u ^ 5 + v * u ^ 2)) + (2 * K ^ 2 * (u ^ 3 + v)) * ((K + 2 * K ^ 3) * u) + K * u ^ 4 := add_le_add (add_le_add (abs_mul_bound hprod hrec) (abs_mul_bound hnum hexp)) hrad
    _ = 3 * K ^ 2 * B * (η * (u ^ 5 + v * u ^ 2)) + 2 * K ^ 2 * (K + 2 * K ^ 3) * (u ^ 4 + v * u) + K * u ^ 4 := by ring
    _ = 3 * K ^ 2 * B * (u ^ 4 + v * u) + 2 * K ^ 2 * (K + 2 * K ^ 3) * (u ^ 4 + v * u) + K * u ^ 4 := by rw [hwrec]
    _ ≤ 3 * K ^ 2 * B * (u ^ 4 + v * u) + 2 * K ^ 2 * (K + 2 * K ^ 3) * (u ^ 4 + v * u) + K * (u ^ 4 + v * u) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hv hu]) hK)
    _ = (3 * K ^ 2 * B + 2 * K ^ 2 * (K + 2 * K ^ 3) + K) * (u ^ 4 + v * u) := by ring

theorem first_numeric {K B η R b β p Γ Γ₁ p₁ : ℝ}
    (hK : 1 ≤ K) (hη : 1 ≤ η) (hR : 2 * η ≤ R)
    (hblo : 1 ≤ K * b) (hbhi : b ≤ K) (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hp : 0 < p) (hpΓ : p ≤ Γ) (hscale : η ≤ K * p) (hΓ₁ : |Γ₁| ≤ K)
    (hfirst : p * p₁ = Γ * Γ₁ - 1 / (4 * (R - η) ^ 3))
    (hΓerr : |Γ - b * η| ≤ K * (1 / η ^ 3 + η ^ 2 / R))
    (hΓ₁err : |Γ₁ - b| ≤ K * (1 / η ^ 4 + η / R))
    (hrec : |1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3))| ≤
      B * (1 / η ^ 5 + 1 / R)) :
    |p₁ - (b + β / (2 * b * η ^ 2))| ≤
      (3 * K ^ 2 * B + 2 * K ^ 2 * (K + 2 * K ^ 3) + K) * (1 / η ^ 4 + η / R) := by
  have hK0 : 0 < K := by linarith only [hK]
  have hη0 : 0 < η := by linarith only [hη]
  have hR0 : 0 < R := by linarith only [hη, hR]
  have hrη : η ≤ R - η := by linarith only [hR]
  have hr0 : 0 < R - η := hη0.trans_le hrη
  have hb0 : 0 < b := positive_slope hK0 hblo
  have hx0 : 0 < b * η := mul_pos hb0 hη0
  have hu0 : 0 ≤ 1 / η := (one_div_pos.mpr hη0).le
  have hu1 : 1 / η ≤ 1 := (div_le_one hη0).2 hη
  have hv0 : 0 ≤ η ^ 2 / R := by positivity
  have hηu : η * (1 / η) = 1 := by field_simp
  have hxscale : η ≤ K * (b * η) := by nlinarith only [mul_le_mul_of_nonneg_right hblo hη0.le]
  have hΓup : |Γ| ≤ 3 * K * η := by rw [abs_of_nonneg (hp.le.trans hpΓ)]; exact gamma_upper_bound hK0.le hη hR hbhi hΓerr
  have hxup : |b * η| ≤ K * η := by rw [abs_of_pos hx0]; exact mul_le_mul_of_nonneg_right hbhi hη0.le
  have hΓn : |Γ - b * η| ≤ K * ((1 / η) ^ 3 + η ^ 2 / R) := by simpa only [one_div_pow] using hΓerr
  have hwfirst : (1 / η) ^ 4 + η ^ 2 / R * (1 / η) = 1 / η ^ 4 + η / R := by field_simp
  have hwrec : (1 / η) ^ 5 + η ^ 2 / R * (1 / η) ^ 2 = 1 / η ^ 5 + 1 / R := by field_simp
  have hΓ₁n : |Γ₁ - b| ≤ K * ((1 / η) ^ 4 + η ^ 2 / R * (1 / η)) := by rwa [hwfirst]
  have hrecn : |1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3))| ≤ B * ((1 / η) ^ 5 + η ^ 2 / R * (1 / η) ^ 2) := by rwa [hwrec]
  have h := first_normalized hK0.le hη0 hb0 hu0 hu1 hv0 hηu hp hr0 hβ0 hβ4 (inverse_scaled hη0 hp hscale) (inverse_scaled hη0 hx0 hxscale) (one_div_le_one_div_of_le hη0 hrη) hΓup hxup hΓ₁ hΓn hΓ₁n hrecn hfirst
  rwa [hwfirst] at h

theorem exists_sharp_value_reciprocal_first_bound (K : ℝ) (hK : 1 ≤ K) :
    ∃ A > 0, ∀ η R b β p Γ Γ₁ p₁ : ℝ,
      1 ≤ η → 2 * η ≤ R → 1 ≤ K * b → b ≤ K → 0 ≤ β → β ≤ 4 →
      0 < p → p ≤ Γ → η ≤ K * p → |Γ₁| ≤ K →
      p ^ 2 = Γ ^ 2 - β - 1 / (4 * (R - η) ^ 2) →
      p * p₁ = Γ * Γ₁ - 1 / (4 * (R - η) ^ 3) →
      |Γ - b * η| ≤ K * (1 / η ^ 3 + η ^ 2 / R) →
      |Γ₁ - b| ≤ K * (1 / η ^ 4 + η / R) →
      |p - (b * η - β / (2 * b * η))| ≤ A * (1 / η ^ 3 + η ^ 2 / R) ∧
      |1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3))| ≤ A * (1 / η ^ 5 + 1 / R) ∧
      |p₁ - (b + β / (2 * b * η ^ 2))| ≤ A * (1 / η ^ 4 + η / R) := by
  let V : ℝ := 2 * K + 14 * K ^ 3
  let B : ℝ := 12 * K ^ 5 + V * K ^ 2
  let F : ℝ := 3 * K ^ 2 * B + 2 * K ^ 2 * (K + 2 * K ^ 3) + K
  have hK0 : 0 < K := by linarith only [hK]
  have hV0 : 0 < V := by dsimp only [V]; positivity
  have hB0 : 0 < B := by dsimp only [B]; positivity
  have hF0 : 0 < F := by dsimp only [F]; positivity
  refine ⟨V + B + F, by positivity, ?_⟩
  intro η R b β p Γ Γ₁ p₁ hη hR hblo hbhi hβ0 hβ4 hp hpΓ hscale hΓ₁ hs hfirst hΓerr hΓ₁err
  have hη0 : 0 < η := by linarith only [hη]
  have hR0 : 0 < R := by linarith only [hη, hR]
  obtain ⟨_, hrough, hvalue⟩ := value_numeric hK hη hR hblo hbhi hβ0 hβ4 hp hpΓ hscale hs hΓerr
  have hrec := reciprocal_numeric hK hη hR0 hblo hβ0 hβ4 hp hscale hrough hvalue
  have hfirst' := first_numeric hK hη hR hblo hbhi hβ0 hβ4 hp hpΓ hscale hΓ₁ hfirst hΓerr hΓ₁err hrec
  have hv : |p - (b * η - β / (2 * b * η))| ≤ V * (1 / η ^ 3 + η ^ 2 / R) := by simpa only [V, mul_assoc] using hvalue
  have hf : |p₁ - (b + β / (2 * b * η ^ 2))| ≤ F * (1 / η ^ 4 + η / R) := hfirst'
  have hr : |1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3))| ≤ B * (1 / η ^ 5 + 1 / R) := hrec
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right (by linarith only [hB0, hF0] : V ≤ V + B + F) (by positivity)), hr.trans (mul_le_mul_of_nonneg_right (by linarith only [hV0, hF0] : B ≤ V + B + F) (by positivity)), hf.trans (mul_le_mul_of_nonneg_right (by linarith only [hV0, hB0] : F ≤ V + B + F) (by positivity))⟩

theorem exists_sharp_value_first_bound (K : ℝ) (hK : 1 ≤ K) :
    ∃ A > 0, ∀ η R b β p Γ Γ₁ p₁ : ℝ,
      1 ≤ η → 2 * η ≤ R → 1 ≤ K * b → b ≤ K → 0 ≤ β → β ≤ 4 →
      0 < p → p ≤ Γ → η ≤ K * p → |Γ₁| ≤ K →
      p ^ 2 = Γ ^ 2 - β - 1 / (4 * (R - η) ^ 2) →
      p * p₁ = Γ * Γ₁ - 1 / (4 * (R - η) ^ 3) →
      |Γ - b * η| ≤ K * (1 / η ^ 3 + η ^ 2 / R) →
      |Γ₁ - b| ≤ K * (1 / η ^ 4 + η / R) →
      |p - (b * η - β / (2 * b * η))| ≤ A * (1 / η ^ 3 + η ^ 2 / R) ∧
      |p₁ - (b + β / (2 * b * η ^ 2))| ≤ A * (1 / η ^ 4 + η / R) := by
  obtain ⟨A, hA, hbound⟩ := exists_sharp_value_reciprocal_first_bound K hK
  refine ⟨A, hA, ?_⟩
  intro η R b β p Γ Γ₁ p₁ hη hR hblo hbhi hβ0 hβ4 hp hpΓ hscale hΓ₁ hs hfirst hΓerr hΓ₁err
  have h := hbound η R b β p Γ Γ₁ p₁ hη hR hblo hbhi hβ0 hβ4 hp hpΓ hscale hΓ₁ hs hfirst hΓerr hΓ₁err
  exact ⟨h.1, h.2.2⟩

end GiantVortex.RadialTrueOverlap
end
