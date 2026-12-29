module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The nonsingular scalar radial coefficient on the physical unit interval. -/

public section
namespace GiantVortex.RadialOrigin

theorem scalar_radial_coefficient_abs_le {n β r a φ : ℝ}
    (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    |n ^ 2 * a ^ 2 + β * r ^ 2 * (φ ^ 2 - 1)| ≤ n ^ 2 + β := by
  have haSq : a ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ ha0 zero_le_one).mpr ha1
  have hφSq : φ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hφ0 zero_le_one).mpr hφ1
  have hrSq : r ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hr0 zero_le_one).mpr hr1
  have hβrSq : β * r ^ 2 ≤ β := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrSq hβ
  calc
    _ ≤ |n ^ 2 * a ^ 2| + |β * r ^ 2 * (φ ^ 2 - 1)| := abs_add_le _ _
    _ = n ^ 2 * a ^ 2 + (β * r ^ 2) * (1 - φ ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg n) (sq_nonneg a)), abs_mul,
        abs_of_nonneg (mul_nonneg hβ (sq_nonneg r)), abs_of_nonpos (sub_nonpos.mpr hφSq),
        neg_sub]
    _ ≤ n ^ 2 + β := by
      simpa only [mul_one] using
        add_le_add (mul_le_mul_of_nonneg_left haSq (sq_nonneg n))
          (mul_le_mul hβrSq (sub_le_self 1 (sq_nonneg φ)) (sub_nonneg.mpr hφSq) hβ)

end GiantVortex.RadialOrigin
end
