/- Copyright (c) 2026. All rights reserved. -/
module

public import GiantVortex.RadialTrueOverlapNumeric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp numerical value expansion, retaining the finite-radius correction. -/

public section
namespace GiantVortex.RadialTrueOverlap
theorem sharp_value_normalized {K u v p Γ β r x : ℝ}
    (hK : 0 ≤ K) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v)
    (hx : 0 < x) (hsum : 0 < p + Γ) (hr : 0 < r)
    (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hxinv : 1 / x ≤ K * u) (hsinv : 1 / (p + Γ) ≤ K * u)
    (hrinv : 1 / r ≤ u)
    (hΓ : |Γ - x| ≤ K * (u ^ 3 + v))
    (hrough : |p - x| ≤ 6 * K * (u + v))
    (hs : p ^ 2 = Γ ^ 2 - β - 1 / (4 * r ^ 2)) :
    |p - (x - β / (2 * x))| ≤ (2 * K + 14 * K ^ 3) * (u ^ 3 + v) := by
  have hweight : u ^ 3 + v ≤ u + v := cubic_weight_le_rough hu hu1
  have herr : |p + Γ - 2 * x| ≤ 7 * K * (u + v) := by
    calc
      |p + Γ - 2 * x| = |(p - x) + (Γ - x)| := congrArg abs (by ring)
      _ ≤ |p - x| + |Γ - x| := abs_add_le _ _
      _ ≤ 6 * K * (u + v) + K * (u + v) := add_le_add hrough (hΓ.trans (mul_le_mul_of_nonneg_left hweight hK))
      _ = 7 * K * (u + v) := by ring
  have hfac : |β / 2 * (1 / x) * (1 / (p + Γ))| ≤ 2 * K ^ 2 * u ^ 2 := by
    calc
      _ = β / 2 * (1 / x) * (1 / (p + Γ)) := abs_of_nonneg (by positivity)
      _ ≤ 2 * (K * u) * (K * u) := by gcongr; linarith only [hβ4]
      _ = 2 * K ^ 2 * u ^ 2 := by ring
  have hrad : |1 / 4 * (1 / r) ^ 2 * (1 / (p + Γ))| ≤ K * u ^ 3 := by
    calc
      _ = 1 / 4 * (1 / r) ^ 2 * (1 / (p + Γ)) := abs_of_nonneg (by positivity)
      _ ≤ 1 * u ^ 2 * (K * u) := by gcongr; norm_num
      _ = K * u ^ 3 := by ring
  have hvu : v * u ^ 2 ≤ v := mul_le_of_le_one_right hv (pow_le_one₀ hu hu1)
  rw [sharp_value_identity hs hx.ne' hsum.ne' hr.ne']
  calc
    _ ≤ |Γ - x| + |(β / 2 * (1 / x) * (1 / (p + Γ))) * (p + Γ - 2 * x)| + |1 / 4 * (1 / r) ^ 2 * (1 / (p + Γ))| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ K * (u ^ 3 + v) + (2 * K ^ 2 * u ^ 2) * (7 * K * (u + v)) + K * u ^ 3 := add_le_add (add_le_add hΓ (abs_mul_bound hfac herr)) hrad
    _ = K * (u ^ 3 + v) + 14 * K ^ 3 * (u ^ 3 + v * u ^ 2) + K * u ^ 3 := by ring
    _ ≤ K * (u ^ 3 + v) + 14 * K ^ 3 * (u ^ 3 + v) + K * (u ^ 3 + v) := by gcongr; linarith only [hvu, hv]
    _ = (2 * K + 14 * K ^ 3) * (u ^ 3 + v) := by ring

theorem gamma_upper_bound {K η R b Γ : ℝ}
    (hK : 0 ≤ K) (hη : 1 ≤ η) (hR : 2 * η ≤ R) (hbhi : b ≤ K)
    (hΓ : |Γ - b * η| ≤ K * (1 / η ^ 3 + η ^ 2 / R)) :
    Γ ≤ 3 * K * η := by
  have hη0 : 0 < η := by linarith only [hη]
  have hR0 : 0 < R := by linarith only [hη, hR]
  have hinv : 1 / η ≤ 1 := (div_le_one hη0).2 hη
  have hcube : 1 / η ^ 3 ≤ η := by simpa only [one_div_pow] using (pow_le_one₀ (le_of_lt (one_div_pos.mpr hη0)) hinv : (1 / η) ^ 3 ≤ 1).trans hη
  have hratio : η ^ 2 / R ≤ η := (div_le_iff₀ hR0).2 (by nlinarith only [mul_le_mul_of_nonneg_left hR hη0.le])
  have hw : 1 / η ^ 3 + η ^ 2 / R ≤ 2 * η := by linarith only [hcube, hratio]
  have hs := mul_le_mul_of_nonneg_left hw hK
  have hb := mul_le_mul_of_nonneg_right hbhi hη0.le
  linarith only [(abs_le.mp hΓ).2, hs, hb]

theorem value_numeric {K η R b β p Γ : ℝ}
    (hK : 1 ≤ K) (hη : 1 ≤ η) (hR : 2 * η ≤ R)
    (hblo : 1 ≤ K * b) (hbhi : b ≤ K) (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hp : 0 < p) (hpΓ : p ≤ Γ) (hscale : η ≤ K * p)
    (hs : p ^ 2 = Γ ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (hΓ : |Γ - b * η| ≤ K * (1 / η ^ 3 + η ^ 2 / R)) :
    p ≤ 3 * K * η ∧ |p - b * η| ≤ 6 * K * (1 / η + η ^ 2 / R) ∧
      |p - (b * η - β / (2 * (b * η)))| ≤
        (2 * K + 14 * K ^ 3) * (1 / η ^ 3 + η ^ 2 / R) := by
  have hK0 : 0 < K := by linarith only [hK]
  have hη0 : 0 < η := by linarith only [hη]
  have hR0 : 0 < R := by linarith only [hη, hR]
  have hrη : η ≤ R - η := by linarith only [hR]
  have hr1 : 1 ≤ R - η := hη.trans hrη
  have hr0 : 0 < R - η := hη0.trans_le hrη
  have hb0 : 0 < b := positive_slope hK0 hblo
  have hx0 : 0 < b * η := mul_pos hb0 hη0
  have hsum : 0 < p + Γ := by linarith only [hp, hpΓ]
  have hu0 : 0 ≤ 1 / η := (one_div_pos.mpr hη0).le
  have hu1 : 1 / η ≤ 1 := (div_le_one hη0).2 hη
  have hv0 : 0 ≤ η ^ 2 / R := by positivity
  have hΓn : |Γ - b * η| ≤ K * ((1 / η) ^ 3 + η ^ 2 / R) := by simpa only [one_div_pow] using hΓ
  have hroughΓ : |Γ - b * η| ≤ K * (1 / η + η ^ 2 / R) := hΓn.trans (mul_le_mul_of_nonneg_left (cubic_weight_le_rough hu0 hu1) hK0.le)
  have hgap := gap_bound hK0.le hη0 hp hpΓ hr1 hβ4 hscale hs
  have hrough : |p - b * η| ≤ 6 * K * (1 / η + η ^ 2 / R) := by
    calc
      _ ≤ |p - Γ| + |Γ - b * η| := abs_sub_le p Γ (b * η)
      _ ≤ 5 * K * (1 / η) + K * (1 / η + η ^ 2 / R) := add_le_add hgap hroughΓ
      _ ≤ 6 * K * (1 / η + η ^ 2 / R) := by nlinarith only [mul_nonneg hK0.le hv0]
  have hxscale : η ≤ K * (b * η) := by nlinarith only [mul_le_mul_of_nonneg_right hblo hη0.le]
  have hsscale : η ≤ K * (p + Γ) := hscale.trans (mul_le_mul_of_nonneg_left (by linarith only [hp, hpΓ] : p ≤ p + Γ) hK0.le)
  have hsharp := sharp_value_normalized hK0.le hu0 hu1 hv0 hx0 hsum hr0 hβ0 hβ4 (inverse_scaled hη0 hx0 hxscale) (inverse_scaled hη0 hsum hsscale) (one_div_le_one_div_of_le hη0 hrη) hΓn hrough hs
  refine ⟨hpΓ.trans (gamma_upper_bound hK0.le hη hR hbhi hΓ), hrough, ?_⟩
  simpa only [one_div_pow] using hsharp

end GiantVortex.RadialTrueOverlap
end
