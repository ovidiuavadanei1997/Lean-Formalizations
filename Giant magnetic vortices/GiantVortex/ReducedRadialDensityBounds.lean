module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar algebra for the core/bridge/exterior split of the reduced virial. -/

public section
namespace GiantVortex.RadialDensity

theorem potential_background_bounds {β φ : ℝ} (hβ : 0 ≤ β)
    (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    β / 2 - β * φ ^ 2 ≤ β / 2 * (1 - φ ^ 2) ^ 2 ∧
      β / 2 * (1 - φ ^ 2) ^ 2 ≤ β / 2 := by
  have hsq : φ ^ 2 ≤ 1 := by nlinarith only [hφ, hφ1]
  have hs0 : 0 ≤ φ ^ 2 := sq_nonneg _
  constructor
  · have hh : 0 ≤ β * (φ ^ 2) ^ 2 := mul_nonneg hβ (sq_nonneg _)
    nlinarith only [hh]
  · have hh : (1 - φ ^ 2) ^ 2 ≤ 1 := by nlinarith only [hsq, hs0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ β / 2)

theorem reduced_density_bridge_bound {β φ Γ C : ℝ}
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hΓ : |Γ| ≤ C) :
    0 ≤ Γ ^ 2 * φ ^ 2 + β / 2 * (1 - φ ^ 2) ^ 2 ∧
      Γ ^ 2 * φ ^ 2 + β / 2 * (1 - φ ^ 2) ^ 2 ≤ C ^ 2 + 2 := by
  have hsq : φ ^ 2 ≤ 1 := by nlinarith only [hφ, hφ1]
  have hC : 0 ≤ C := (abs_nonneg Γ).trans hΓ
  have hg : Γ ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg Γ) hC).mpr hΓ
  have hh := mul_le_of_le_one_right (sq_nonneg Γ) hsq
  have hp := (potential_background_bounds hβ hφ hφ1).2
  exact ⟨by positivity, by linarith only [hg, hh, hp, hβ4]⟩

theorem reduced_density_exponential_bound {β φ Γ C c t : ℝ}
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hΓ0 : 0 ≤ Γ) (hC : 0 ≤ C)
    (hΓ : Γ ≤ C * Real.exp (-c * t))
    (hH : 1 - φ ≤ C * Real.exp (-c * t)) :
    Γ ^ 2 * φ ^ 2 + β / 2 * (1 - φ ^ 2) ^ 2 ≤
      9 * C ^ 2 * Real.exp (-(2 * c) * t) := by
  have hsq : φ ^ 2 ≤ 1 := by nlinarith only [hφ, hφ1]
  have hΓsq := (sq_le_sq₀ hΓ0 (mul_nonneg hC (Real.exp_pos _).le)).mpr hΓ
  have hHsq := (sq_le_sq₀ (sub_nonneg.mpr hφ1) (mul_nonneg hC (Real.exp_pos _).le)).mpr hH
  have hp : (1 - φ ^ 2) ^ 2 ≤ 4 * (1 - φ) ^ 2 := by
    have ha : 0 ≤ 1 - φ ^ 2 := by nlinarith only [hsq]
    have hb : 1 - φ ^ 2 ≤ 2 * (1 - φ) := by nlinarith only [sq_nonneg (1 - φ)]
    have hh := (sq_le_sq₀ ha (by positivity)).mpr hb
    nlinarith only [hh]
  have hpot : β / 2 * (1 - φ ^ 2) ^ 2 ≤ 8 * (C * Real.exp (-c * t)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ β / 2)
    have h2 := mul_le_mul_of_nonneg_right hβ4 (sq_nonneg (1 - φ))
    nlinarith only [h1, h2, hHsq]
  have hg := mul_le_of_le_one_right (sq_nonneg Γ) hsq
  have he : (C * Real.exp (-c * t)) ^ 2 = C ^ 2 * Real.exp (-(2 * c) * t) := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [he] at hΓsq hpot
  linarith only [hg, hΓsq, hpot]

end GiantVortex.RadialDensity
end
