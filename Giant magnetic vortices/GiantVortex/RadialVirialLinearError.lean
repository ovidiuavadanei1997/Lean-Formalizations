module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common radius-linear bound for the fixed-cutoff virial errors. -/

public section
namespace GiantVortex.RadialLocalization

theorem virial_error_le_linear {β R L K A G D C rate : ℝ}
    (hβ4 : β ≤ 4) (hR : 1 ≤ R) (hL : 0 ≤ L) (hK : 0 ≤ K) (hKR : K ≤ R)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hD : 0 ≤ D) (hrate : 0 < rate) :
    ((R - L) * D + β * (A * R * G)) +
      (D ^ 2 + 2) * (R + K) * (K + L) +
      9 * C ^ 2 * ((R + K) / (2 * rate) + 1 / (2 * rate) ^ 2) + 2 * L * R ≤
      (D + 4 * A * G + 2 * (D ^ 2 + 2) * (K + L) +
        9 * C ^ 2 * (1 / rate + 1 / (2 * rate) ^ 2) + 2 * L) * R := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h1 := mul_le_mul_of_nonneg_right (sub_le_self R hL) hD
  have h2 := mul_le_mul_of_nonneg_right hβ4 (mul_nonneg (mul_nonneg hA hR0) hG)
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show R + K ≤ 2 * R by linarith only [hKR])
      (add_nonneg hK hL)) (show 0 ≤ D ^ 2 + 2 by positivity)
  have ht1 : (R + K) / (2 * rate) ≤ R / rate := by
    calc
      (R + K) / (2 * rate) ≤ (2 * R) / (2 * rate) :=
        div_le_div_of_nonneg_right (by linarith only [hKR]) (by positivity)
      _ = R / rate := by field_simp
  have ht2 : 1 / (2 * rate) ^ 2 ≤ R / (2 * rate) ^ 2 :=
    div_le_div_of_nonneg_right hR (sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2)
    (show 0 ≤ 9 * C ^ 2 by positivity)
  have hh := add_le_add_right (add_le_add (add_le_add (add_le_add h1 h2) h3) ht) (2 * L * R)
  convert hh using 1 <;> ring

end GiantVortex.RadialLocalization
end
