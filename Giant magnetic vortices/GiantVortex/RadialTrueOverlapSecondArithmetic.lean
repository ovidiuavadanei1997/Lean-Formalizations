module

public import GiantVortex.RadialFiniteWeberReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Elementary numerical bounds for the sharp second overlap derivative. -/

public section
namespace GiantVortex.RadialTrueOverlap
theorem sharp_value_implies_rough {K A η R b β p : ℝ}
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hη : 1 ≤ η) (hR : 0 < R)
    (hb : 1 ≤ K * b) (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hsharp : |p - (b * η - β / (2 * b * η))| ≤
      A * (1 / η ^ 3 + η ^ 2 / R)) :
    |p - b * η| ≤ (A + 2 * K) * (1 / η + η ^ 2 / R) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have hb0 : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hb) hK0.le
  have hcube : η ≤ η ^ 3 := by nlinarith only [hη, sq_nonneg (η - 1)]
  have hdecay : 1 / η ^ 3 ≤ 1 / η := one_div_le_one_div_of_le hη0 hcube
  have hcorr : β / (2 * b * η) ≤ 2 * K / η := (div_le_div_iff₀ (by positivity) hη0).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hβ4 hη0.le, mul_le_mul_of_nonneg_right hb hη0.le])
  have hcorr0 : 0 ≤ β / (2 * b * η) := by positivity
  have heq : p - b * η = (p - (b * η - β / (2 * b * η))) - β / (2 * b * η) := by ring
  have hsplit : |p - b * η| ≤ |p - (b * η - β / (2 * b * η))| + β / (2 * b * η) := heq.symm ▸ (by simpa only [abs_of_nonneg hcorr0] using abs_sub (p - (b * η - β / (2 * b * η))) (β / (2 * b * η)))
  have hscale := mul_le_mul_of_nonneg_left hdecay hA
  have htail : 0 ≤ 2 * K * (η ^ 2 / R) := by positivity
  simp only [div_eq_mul_inv] at hcorr hscale htail hsharp ⊢
  simp only [div_eq_mul_inv] at hsplit
  nlinarith only [hsplit, hsharp, hcorr, hscale, htail]

theorem square_cube_split {p x b d : ℝ} (hp : 0 < p) (hx : 0 < x) :
    d ^ 2 / p ^ 3 - b ^ 2 / x ^ 3 =
      (d - b) * (d + b) / p ^ 3 +
        b ^ 2 * (x - p) * (p ^ 2 + p * x + x ^ 2) / (p ^ 3 * x ^ 3) := by
  field_simp
  ring

theorem square_cube_abs_le {p x b d : ℝ} (hp : 0 < p) (hx : 0 < x) :
    |d ^ 2 / p ^ 3 - b ^ 2 / x ^ 3| ≤
      |d - b| * |d + b| * (1 / p ^ 3) +
        b ^ 2 * |p - x| * (p ^ 2 + p * x + x ^ 2) * (1 / p ^ 3) * (1 / x ^ 3) := by
  have hbracket : 0 ≤ p ^ 2 + p * x + x ^ 2 := by positivity
  have ht := abs_add_le ((d - b) * (d + b) / p ^ 3) (b ^ 2 * (x - p) * (p ^ 2 + p * x + x ^ 2) / (p ^ 3 * x ^ 3))
  simp only [abs_div, abs_mul, abs_pow, abs_of_pos hp, abs_of_pos hx, sq_abs, abs_of_nonneg hbracket, abs_sub_comm x p] at ht
  rw [square_cube_split hp hx]
  convert ht using 1; ring

theorem second_slope_rate {η R : ℝ} (hη : 1 ≤ η) (hR : 0 < R) :
    (1 / η ^ 4 + η / R) * (1 / η ^ 3) ≤ 1 / η ^ 5 + 1 / R := by
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have hfirst : 1 / η ^ 7 ≤ 1 / η ^ 5 := one_div_le_one_div_of_le (pow_pos hη0 5) (pow_le_pow_right₀ hη (by norm_num : 5 ≤ 7))
  have hden : R ≤ η ^ 2 * R := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hη (n := 2)) hR.le]
  have hsecond : 1 / (η ^ 2 * R) ≤ 1 / R := one_div_le_one_div_of_le hR hden
  have heq : (1 / η ^ 4 + η / R) * (1 / η ^ 3) = 1 / η ^ 7 + 1 / (η ^ 2 * R) := by field_simp
  rw [heq]
  exact add_le_add hfirst hsecond

theorem sharp_square_cube_bound {K D η R b p d : ℝ}
    (hK : 1 ≤ K) (hD : 0 ≤ D) (hη : 1 ≤ η) (hR : 0 < R)
    (hb : 1 ≤ K * b) (hbK : b ≤ K) (hp : 0 < p)
    (hpK : p ≤ 3 * K * η) (hscale : η ≤ K * p)
    (hd : |d| ≤ K) (hdiff : |d - b| ≤ K * (1 / η ^ 4 + η / R))
    (hrough : |p - b * η| ≤ D * (1 / η + η ^ 2 / R)) :
    |d ^ 2 / p ^ 3 - b ^ 2 / (b * η) ^ 3| ≤
      (2 * K ^ 5 + 13 * D * K ^ 10) * (1 / η ^ 5 + 1 / R) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have hb0 : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hb) hK0.le
  have hx0 : 0 < b * η := mul_pos hb0 hη0
  have hxK : b * η ≤ K * η := mul_le_mul_of_nonneg_right hbK hη0.le
  have hxscale : η ≤ K * (b * η) := by nlinarith only [mul_le_mul_of_nonneg_right hb hη0.le]
  have hpInv := GiantVortex.RadialFiniteWeber.reciprocal_power_le hη0 hp hscale 3
  have hxInv := GiantVortex.RadialFiniteWeber.reciprocal_power_le hη0 hx0 hxscale 3
  have hbSq : b ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hb0.le hbK 2
  have hsum : |d + b| ≤ 2 * K := by linarith only [(abs_add_le d b).trans (add_le_add hd (le_of_eq (abs_of_pos hb0))), hbK]
  have hbox : p ^ 2 + p * (b * η) + (b * η) ^ 2 ≤ (3 * K * η) ^ 2 + (3 * K * η) * (K * η) + (K * η) ^ 2 := by gcongr
  have hbracket : p ^ 2 + p * (b * η) + (b * η) ^ 2 ≤ 13 * K ^ 2 * η ^ 2 := by nlinarith only [hbox]
  have ht1 : |d - b| * |d + b| * (1 / p ^ 3) ≤ (K * (1 / η ^ 4 + η / R)) * (2 * K) * (K ^ 3 / η ^ 3) := by gcongr
  have ht2 : b ^ 2 * |p - b * η| * (p ^ 2 + p * (b * η) + (b * η) ^ 2) * (1 / p ^ 3) * (1 / (b * η) ^ 3) ≤ K ^ 2 * (D * (1 / η + η ^ 2 / R)) * (13 * K ^ 2 * η ^ 2) * (K ^ 3 / η ^ 3) * (K ^ 3 / η ^ 3) := by gcongr
  have heq1 : (K * (1 / η ^ 4 + η / R)) * (2 * K) * (K ^ 3 / η ^ 3) = (2 * K ^ 5) * ((1 / η ^ 4 + η / R) * (1 / η ^ 3)) := by ring
  have heq2 : K ^ 2 * (D * (1 / η + η ^ 2 / R)) * (13 * K ^ 2 * η ^ 2) * (K ^ 3 / η ^ 3) * (K ^ 3 / η ^ 3) = (13 * D * K ^ 10) * (1 / η ^ 5 + 1 / (η ^ 2 * R)) := by field_simp
  have ht1final := (ht1.trans_eq heq1).trans (mul_le_mul_of_nonneg_left (second_slope_rate hη hR) (by positivity : 0 ≤ 2 * K ^ 5))
  have hden : R ≤ η ^ 2 * R := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hη (n := 2)) hR.le]
  have htailrate : 1 / (η ^ 2 * R) ≤ 1 / R := one_div_le_one_div_of_le hR hden
  have ht2final := (ht2.trans_eq heq2).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 / η ^ 5)) htailrate) (by positivity : 0 ≤ 13 * D * K ^ 10))
  have hsplit := square_cube_abs_le hp hx0 (b := b) (d := d)
  nlinarith only [hsplit, ht1final, ht2final]

end GiantVortex.RadialTrueOverlap
end
