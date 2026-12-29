module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform coefficient bounds for the two exact translated radial equations. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_rhs_abs_le {d φ Γ g : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    |-d * g + (d ^ 2 + 2 * φ ^ 2) * Γ| ≤ 4 * max |Γ| |g| := by
  have hd2 : d ^ 2 ≤ 1 := by nlinarith only [hd0, hd1]
  have hφ2 : φ ^ 2 ≤ 1 := by nlinarith only [hφ0, hφ1]
  have hc0 : 0 ≤ d ^ 2 + 2 * φ ^ 2 := by positivity
  have hc3 : d ^ 2 + 2 * φ ^ 2 ≤ 3 := by linarith only [hd2, hφ2]
  have hfirst : d * |g| ≤ |g| := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 (abs_nonneg g)
  have hsecond := mul_le_mul_of_nonneg_right hc3 (abs_nonneg Γ)
  calc
    |-d * g + (d ^ 2 + 2 * φ ^ 2) * Γ| ≤ |-d * g| + |(d ^ 2 + 2 * φ ^ 2) * Γ| := abs_add_le _ _
    _ = d * |g| + (d ^ 2 + 2 * φ ^ 2) * |Γ| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hd0, abs_mul, abs_of_nonneg hc0]
    _ ≤ |g| + 3 * |Γ| := add_le_add hfirst hsecond
    _ ≤ 4 * max |Γ| |g| := by linarith only [le_max_left |Γ| |g|, le_max_right |Γ| |g|]

theorem scalar_forcing_abs_le {φ Γ β G : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hG : 0 ≤ G) (hΓ : |Γ| ≤ G) :
    |Γ ^ 2 * φ + β * φ * (φ ^ 2 - 1)| ≤ G ^ 2 + 4 := by
  have hφ2 : φ ^ 2 ≤ 1 := by nlinarith only [hφ0, hφ1]
  have hΓ2 : Γ ^ 2 ≤ G ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg Γ) hG).mpr hΓ
  have hfirst : Γ ^ 2 * φ ≤ G ^ 2 :=
    (show Γ ^ 2 * φ ≤ Γ ^ 2 from by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hφ1 (sq_nonneg Γ)).trans hΓ2
  have hβφ0 : 0 ≤ β * φ := mul_nonneg hβ0 hφ0
  have hβφ : β * φ ≤ 4 := by
    simpa only [mul_one] using mul_le_mul hβ4 hφ1 hφ0 (by norm_num : (0 : ℝ) ≤ 4)
  have hsecond : (β * φ) * (1 - φ ^ 2) ≤ 4 :=
    (show (β * φ) * (1 - φ ^ 2) ≤ β * φ from by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sub_le_self (1 : ℝ) (sq_nonneg φ)) hβφ0).trans hβφ
  calc
    |Γ ^ 2 * φ + β * φ * (φ ^ 2 - 1)| ≤ |Γ ^ 2 * φ| + |β * φ * (φ ^ 2 - 1)| := abs_add_le _ _
    _ = Γ ^ 2 * φ + (β * φ) * (1 - φ ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg Γ) hφ0), abs_mul, abs_of_nonneg hβφ0,
        abs_of_nonpos (sub_nonpos.mpr hφ2)]
      ring
    _ ≤ G ^ 2 + 4 := add_le_add hfirst hsecond

end GiantVortex.RadialCore
end
