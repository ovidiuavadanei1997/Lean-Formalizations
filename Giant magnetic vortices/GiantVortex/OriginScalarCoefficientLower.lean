module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The scalar radial coefficient dominates the degree-dependent origin power. -/

public section
namespace GiantVortex.RadialOrigin

theorem magnetic_half_le_of_lower_parabola {R r a : ℝ} (hR : 2 ≤ R)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 1 - r ^ 2 / R ^ 2 ≤ a) : 1 / 2 ≤ a := by
  have hdiv : r ^ 2 / R ^ 2 ≤ 1 / 2 :=
    (div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hR))).mpr
      (by nlinarith only [(sq_le_sq₀ hr zero_le_one).mpr hr1,
        (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) ((by norm_num : (0 : ℝ) ≤ 2).trans hR)).mpr hR])
  linarith only [hdiv, ha]

theorem scalar_radial_coefficient_ge_third_degree {N σ β r a φ : ℝ}
    (hN : 6 ≤ N) (hσ : 0 ≤ σ) (hσN : σ ≤ N / 3)
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 1 / 2 ≤ a) :
    σ ^ 2 ≤ N ^ 2 * a ^ 2 + β * r ^ 2 * (φ ^ 2 - 1) := by
  have haSq : (1 : ℝ) / 4 ≤ a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1 / 2)]
  have hσSq : σ ^ 2 ≤ (N / 3) ^ 2 :=
    (sq_le_sq₀ hσ (hσ.trans hσN)).mpr hσN
  have hβr : β * r ^ 2 ≤ 4 := by
    simpa only [one_pow, mul_one] using
      mul_le_mul hβ4 ((sq_le_sq₀ hr zero_le_one).mpr hr1) (sq_nonneg r)
        (by norm_num : (0 : ℝ) ≤ 4)
  nlinarith only [hN, sq_nonneg (N - 6), hσSq, hβr,
    mul_le_mul_of_nonneg_left haSq (sq_nonneg N),
    mul_nonneg (mul_nonneg hβ (sq_nonneg r)) (sq_nonneg φ)]

end GiantVortex.RadialOrigin
end
