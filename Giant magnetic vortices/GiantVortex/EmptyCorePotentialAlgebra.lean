module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit empty-core algebra, including the singular curvature term. -/

public section
namespace GiantVortex.EmptyCore

theorem gauge_factorization (N R u : ℝ) (hR : R ≠ 0) (hu : u ≠ 0) :
    N / u - N * u / R ^ 2 = (N / R ^ 2) * (R - u) * (R + u) / u := by
  field_simp [hR, hu]
  ring

theorem potential_lower_of_gauge {Γ u β : ℝ} (hu : 0 < u)
    (hΓ : 4 ≤ Γ) (hΓu : 1 ≤ Γ * u) (hβ : β ≤ 4) :
    Γ ^ 2 / 2 ≤ Γ ^ 2 - β - 1 / (4 * u ^ 2) := by
  have hs : 1 ≤ (Γ * u) ^ 2 := by
    simpa only [one_mul, ← pow_two, one_pow] using
      mul_le_mul hΓu hΓu zero_le_one (zero_le_one.trans hΓu)
  have hcurv : 1 / (4 * u ^ 2) ≤ Γ ^ 2 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * u ^ 2)).mpr
    nlinarith only [hs]
  have hsq : 16 ≤ Γ ^ 2 := by nlinarith only [hΓ, sq_nonneg (Γ - 4)]
  linarith only [hcurv, hβ, hsq]

theorem gauge_ge_slope_distance {N R u : ℝ} (hu : 0 < u) (hRu : u < R)
    (hN : 0 ≤ N) :
    (N / R ^ 2) * (R - u) ≤ N / u - N * u / R ^ 2 := by
  rw [gauge_factorization N R u (hu.trans hRu).ne' hu.ne']
  apply (le_div_iff₀ hu).mpr
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (hu.trans hRu).le)
    (mul_nonneg (div_nonneg hN (sq_nonneg R)) (sub_nonneg.mpr hRu.le))

theorem gauge_radius_ge_of_distance {N R u : ℝ} (hu : 0 < u)
    (hη : 1 ≤ R - u) (hA : 4 ≤ (N / R ^ 2) * (R - u)) :
    1 ≤ (N / u - N * u / R ^ 2) * u := by
  have hR : 0 < R := by linarith only [hu, hη]
  rw [gauge_factorization N R u hR.ne' hu.ne', div_mul_cancel₀ _ hu.ne']
  have hRu : 1 ≤ R + u := by linarith only [hu, hη]
  have hprod := mul_le_mul hA hRu zero_le_one (by linarith only [hA])
  linarith only [hprod]

end GiantVortex.EmptyCore
end
