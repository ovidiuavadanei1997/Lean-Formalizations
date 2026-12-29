module

public import GiantVortex.RadialTrueOverlapSecondArithmetic
public import GiantVortex.RadialTrueOverlapSecondRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The conditional sharp second-derivative estimate, consuming the sharp value estimate. -/

public section
namespace GiantVortex.RadialTrueOverlap
theorem exists_sharp_second_bound (K A : ℝ) (hK : 1 ≤ K) (hA : 0 ≤ A) :
    ∃ B > 0, ∀ (η R b β p Γ Γ₁ Γ₂ p₂ : ℝ),
      1 ≤ η → 2 * η ≤ R → 0 ≤ β → β ≤ 4 →
      1 ≤ K * b → b ≤ K → 1 ≤ p → p ≤ 3 * K * η → η ≤ K * p →
      0 ≤ Γ → Γ ≤ 2 * p → |Γ₁| ≤ K →
      |Γ₁ - b| ≤ K * (1 / η ^ 4 + η / R) →
      |Γ₂| ≤ K * (1 / η ^ 5 + 1 / R) →
      |p - (b * η - β / (2 * b * η))| ≤ A * (1 / η ^ 3 + η ^ 2 / R) →
      p₂ = Γ * Γ₂ / p - (β + 1 / (4 * (R - η) ^ 2)) * Γ₁ ^ 2 / p ^ 3 +
        Γ * Γ₁ / (2 * (R - η) ^ 3 * p ^ 3) - 1 / (16 * (R - η) ^ 6 * p ^ 3) -
          3 / (4 * (R - η) ^ 4 * p) →
      |p₂ + β / (b * η ^ 3)| ≤ B * (1 / η ^ 5 + 1 / R) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨2 * K + 4 * (2 * K ^ 5 + 13 * (A + 2 * K) * K ^ 10) + 2 * K ^ 2 + 4 * K + 9, by positivity, ?_⟩
  intro η R b β p Γ Γ₁ Γ₂ p₂ hη hwindow hβ hβ4 hb hbK hp hpK hscale hΓ hΓp hΓ₁ hΓ₁err hΓ₂ hsharp hcancel
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have hR : 0 < R := by linarith only [hη, hwindow]
  have hr : 1 ≤ R - η := by linarith only [hη, hwindow]
  have hr0 : 0 < R - η := zero_lt_one.trans_le hr
  have hrcomp : R ≤ 2 * (R - η) := by linarith only [hwindow]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hb0 : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hb) hK0.le
  have hrough := sharp_value_implies_rough hK hA hη hR hb hβ hβ4 hsharp
  have hcube := sharp_square_cube_bound hK (by positivity : 0 ≤ A + 2 * K) hη hR hb hbK hp0 hpK hscale hΓ₁ hΓ₁err hrough
  have hratio : Γ / p ≤ 2 := (div_le_iff₀ hp0).mpr hΓp
  have hratio0 : 0 ≤ Γ / p := div_nonneg hΓ hp0.le
  have hGterm0 : |Γ * Γ₂ / p| = Γ / p * |Γ₂| := by rw [abs_div, abs_mul, abs_of_nonneg hΓ, abs_of_pos hp0]; ring
  have hGterm : |Γ * Γ₂ / p| ≤ (2 * K) * (1 / η ^ 5 + 1 / R) := calc
    |Γ * Γ₂ / p| = Γ / p * |Γ₂| := hGterm0
    _ ≤ 2 * (K * (1 / η ^ 5 + 1 / R)) := mul_le_mul hratio hΓ₂ (abs_nonneg Γ₂) (by norm_num)
    _ = (2 * K) * (1 / η ^ 5 + 1 / R) := by ring
  have hlead0 := mul_le_mul hβ4 hcube (abs_nonneg (Γ₁ ^ 2 / p ^ 3 - b ^ 2 / (b * η) ^ 3)) (by norm_num : (0 : ℝ) ≤ 4)
  have hlead : |β * (Γ₁ ^ 2 / p ^ 3 - b ^ 2 / (b * η) ^ 3)| ≤ (4 * (2 * K ^ 5 + 13 * (A + 2 * K) * K ^ 10)) * (1 / η ^ 5 + 1 / R) := by simpa only [abs_mul, abs_of_nonneg hβ, mul_assoc] using hlead0
  have hdSq : |Γ₁ ^ 2| ≤ K ^ 2 := by simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg Γ₁) hΓ₁ 2
  have hnum : |Γ / p * Γ₁| ≤ 2 * K := by simpa only [abs_mul, abs_of_nonneg hratio0] using mul_le_mul hratio hΓ₁ (abs_nonneg Γ₁) (by norm_num : (0 : ℝ) ≤ 2)
  have ht2 := second_radius_monomial hr hR hrcomp hp (by norm_num : (1 : ℝ) ≤ 4) hdSq 1 3
  have ht3 := second_radius_monomial hr hR hrcomp hp (by norm_num : (1 : ℝ) ≤ 2) hnum 2 2
  have ht4 := second_radius_monomial hr hR hrcomp hp (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : |(1 : ℝ)| ≤ 1) 5 3
  have ht5 := second_radius_monomial hr hR hrcomp hp (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : |(3 : ℝ)| ≤ 3) 3 1
  have heq := second_cancelled_error_identity hη0 hr0 hb0 hp0 hcancel
  have htri : |p₂ + β / (b * η ^ 3)| ≤ |Γ * Γ₂ / p| + |β * (Γ₁ ^ 2 / p ^ 3 - b ^ 2 / (b * η) ^ 3)| + |Γ₁ ^ 2 / (4 * (R - η) ^ 2 * p ^ 3)| + |(Γ / p * Γ₁) / (2 * (R - η) ^ 3 * p ^ 2)| + |1 / (16 * (R - η) ^ 6 * p ^ 3)| + |3 / (4 * (R - η) ^ 4 * p)| := by
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  have hrate : 1 / R ≤ 1 / η ^ 5 + 1 / R := le_add_of_nonneg_left (by positivity)
  have hrad := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ 2 * K ^ 2 + 4 * K + 8)
  have hpos : 0 ≤ 1 / η ^ 5 + 1 / R := by positivity
  norm_num only [Nat.reduceAdd, pow_one] at ht2 ht3 ht4 ht5
  nlinarith only [htri, hGterm, hlead, ht2, ht3, ht4, ht5, hrad, hpos]

end GiantVortex.RadialTrueOverlap
end
