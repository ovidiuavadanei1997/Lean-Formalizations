/- Copyright (c) 2026. All rights reserved. -/
module

public import GiantVortex.RadialTrueOverlapValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reciprocal expansion derived from the sharp numerical value estimate. -/

public section
namespace GiantVortex.RadialTrueOverlap
theorem reciprocal_normalized {K A u v p x β : ℝ}
    (hK : 0 ≤ K) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v)
    (hp : 0 < p) (hx : 0 < x) (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hpinv : 1 / p ≤ K * u) (hxinv : 1 / x ≤ K * u)
    (hrough : |p - x| ≤ 6 * K * (u + v))
    (hsharp : |p - (x - β / (2 * x))| ≤ A * (u ^ 3 + v)) :
    |1 / p - (1 / x + β / (2 * x ^ 3))| ≤
      (12 * K ^ 5 + A * K ^ 2) * (u ^ 5 + v * u ^ 2) := by
  have hfac : |β / 2 * (1 / p) * (1 / x) ^ 3| ≤ 2 * K ^ 4 * u ^ 4 := by
    calc
      _ = β / 2 * (1 / p) * (1 / x) ^ 3 := abs_of_nonneg (by positivity)
      _ ≤ 2 * (K * u) * (K * u) ^ 3 := by gcongr; linarith only [hβ4]
      _ = 2 * K ^ 4 * u ^ 4 := by ring
  have hfac2 : |(1 / p) * (1 / x)| ≤ K ^ 2 * u ^ 2 := by
    calc
      _ = (1 / p) * (1 / x) := abs_of_nonneg (by positivity)
      _ ≤ (K * u) * (K * u) := mul_le_mul hpinv hxinv (by positivity) (by positivity)
      _ = K ^ 2 * u ^ 2 := by ring
  have hrough' : |x - p| ≤ 6 * K * (u + v) := by simpa only [abs_sub_comm] using hrough
  have hvu : v * u ^ 4 ≤ v * u ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu hu1 (by decide : 2 ≤ 4)) hv
  rw [reciprocal_error_identity hp.ne' hx.ne']
  calc
    _ ≤ |(β / 2 * (1 / p) * (1 / x) ^ 3) * (x - p)| + |(p - (x - β / (2 * x))) * ((1 / p) * (1 / x))| := abs_sub _ _
    _ ≤ (2 * K ^ 4 * u ^ 4) * (6 * K * (u + v)) + (A * (u ^ 3 + v)) * (K ^ 2 * u ^ 2) := add_le_add (abs_mul_bound hfac hrough') (abs_mul_bound hsharp hfac2)
    _ = 12 * K ^ 5 * (u ^ 5 + v * u ^ 4) + A * K ^ 2 * (u ^ 5 + v * u ^ 2) := by ring
    _ ≤ 12 * K ^ 5 * (u ^ 5 + v * u ^ 2) + A * K ^ 2 * (u ^ 5 + v * u ^ 2) := by gcongr
    _ = (12 * K ^ 5 + A * K ^ 2) * (u ^ 5 + v * u ^ 2) := by ring

theorem reciprocal_numeric {K A η R b β p : ℝ}
    (hK : 1 ≤ K) (hη : 1 ≤ η) (hR : 0 < R)
    (hblo : 1 ≤ K * b) (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hp : 0 < p) (hscale : η ≤ K * p)
    (hrough : |p - b * η| ≤ 6 * K * (1 / η + η ^ 2 / R))
    (hsharp : |p - (b * η - β / (2 * (b * η)))| ≤ A * (1 / η ^ 3 + η ^ 2 / R)) :
    |1 / p - (1 / (b * η) + β / (2 * (b * η) ^ 3))| ≤
      (12 * K ^ 5 + A * K ^ 2) * (1 / η ^ 5 + 1 / R) := by
  have hK0 : 0 < K := by linarith only [hK]
  have hη0 : 0 < η := by linarith only [hη]
  have hb0 : 0 < b := positive_slope hK0 hblo
  have hx0 : 0 < b * η := mul_pos hb0 hη0
  have hu0 : 0 ≤ 1 / η := (one_div_pos.mpr hη0).le
  have hu1 : 1 / η ≤ 1 := (div_le_one hη0).2 hη
  have hxscale : η ≤ K * (b * η) := by nlinarith only [mul_le_mul_of_nonneg_right hblo hη0.le]
  have hsharpn : |p - (b * η - β / (2 * (b * η)))| ≤ A * ((1 / η) ^ 3 + η ^ 2 / R) := by simpa only [one_div_pow] using hsharp
  have h := reciprocal_normalized hK0.le hu0 hu1 (by positivity : 0 ≤ η ^ 2 / R) hp hx0 hβ0 hβ4 (inverse_scaled hη0 hp hscale) (inverse_scaled hη0 hx0 hxscale) hrough hsharpn
  have hw : (1 / η) ^ 5 + η ^ 2 / R * (1 / η) ^ 2 = 1 / η ^ 5 + 1 / R := by field_simp
  rwa [hw] at h

end GiantVortex.RadialTrueOverlap
end
