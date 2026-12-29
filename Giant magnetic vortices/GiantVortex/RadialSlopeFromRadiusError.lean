module

public import GiantVortex.RadialLeadingRadius
import Mathlib.Tactic.Positivity

/-! The inverse-square step after an absolute radius error bound. -/

public section
namespace GiantVortex.RadialLocalization

theorem slope_error_of_radius_error {n β R R₀ D : ℝ}
    (hβ : 0 < β) (hβ4 : β ≤ 4) (hR : 0 < R) (hR₀ : 0 < R₀)
    (hsq : R₀ ^ 2 = 2 * n / Real.sqrt β)
    (hD : 0 ≤ D) (hDR : D ≤ R) (herror : |R - R₀| ≤ D) :
    |2 * n / R ^ 2 - Real.sqrt β| ≤ 6 * D / R := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs2 : Real.sqrt β ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [hβ4]⟩
  have hsum : R₀ + R ≤ 3 * R := by
    have hh := (abs_le.mp herror).1
    linarith only [hh, hDR]
  have hprod : Real.sqrt β * R₀ ^ 2 = 2 * n := by
    rw [hsq]
    field_simp
  have hid : 2 * n / R ^ 2 - Real.sqrt β =
      Real.sqrt β * (R₀ - R) * (R₀ + R) / R ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hR.ne')).mpr
    field_simp
    nlinarith only [hprod]
  rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos hs,
    abs_of_pos (add_pos hR₀ hR), abs_of_pos (sq_pos_of_pos hR)]
  have herr : |R₀ - R| ≤ D := by simpa only [abs_sub_comm] using herror
  have hnum := mul_le_mul
    (mul_le_mul hs2 herr (abs_nonneg _) (by norm_num)) hsum
    (add_pos hR₀ hR).le (mul_nonneg (by norm_num) hD)
  calc
    Real.sqrt β * |R₀ - R| * (R₀ + R) / R ^ 2 ≤ (2 * D * (3 * R)) / R ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 6 * D / R := by field_simp; ring

end GiantVortex.RadialLocalization
end
