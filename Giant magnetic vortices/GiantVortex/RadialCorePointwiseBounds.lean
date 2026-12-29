module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise bounds for the two parts of the deep-core magnetic source. -/

public section
namespace GiantVortex.RadialCore

theorem source_le_of_linear_bound {u a φ B : ℝ}
    (hu : 0 < u) (ha : a ≤ 1) (hφ : 0 ≤ φ) (hlinear : φ ≤ B * u) :
    a * φ ^ 2 / u ≤ B ^ 2 * u := by
  have hs := pow_le_pow_left₀ hφ hlinear 2
  have haφ := mul_le_mul_of_nonneg_right ha (sq_nonneg φ)
  apply (div_le_iff₀ hu).mpr
  nlinarith only [hs, haφ]

theorem source_le_of_weighted_bound {u a φ D : ℝ}
    (hu : 0 < u) (ha : a ≤ 1) (hweighted : u * φ ^ 2 ≤ D) :
    a * φ ^ 2 / u ≤ D / u ^ 2 := by
  have haφ := mul_le_mul_of_nonneg_right ha (sq_nonneg φ)
  have hdiv : a * φ ^ 2 / u ≤ φ ^ 2 / u :=
    div_le_div_of_nonneg_right (by simpa only [one_mul] using haφ) hu.le
  have hid : φ ^ 2 / u = (u * φ ^ 2) / u ^ 2 := by field_simp
  exact hdiv.trans (hid.trans_le (div_le_div_of_nonneg_right hweighted (sq_nonneg u)))

theorem deep_gaussian_exp_le {R u c : ℝ} (hR : 0 ≤ R) (hu : u ≤ R / 2) (hc : 0 ≤ c) :
    Real.exp (-c * (R - u) ^ 2) ≤ Real.exp (-c * R ^ 2 / 4) := by
  have hgap : R / 2 ≤ R - u := by linarith only [hu]
  have hsq := (sq_le_sq₀ (div_nonneg hR (by norm_num : (0 : ℝ) ≤ 2)) ((div_nonneg hR (by norm_num : (0 : ℝ) ≤ 2)).trans hgap)).mpr hgap
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left hsq hc
  nlinarith only [hm]

end GiantVortex.RadialCore
end
