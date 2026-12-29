module

public import GiantVortex.ModifiedBesselRecessiveExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The leading term after the physical radial renormalization is exactly
sqrt(R/(R+y)). The estimates here retain this factor on the entire ray. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem leading_radial_factor (q R y : ℝ) (hq : 0 < q) (hR : 0 < R) (hy : 0 ≤ y) :
    Real.exp (q * y) * (Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) *
      (Real.sqrt (Real.pi / (2 * (q * (R + y)))) * Real.exp (-(q * (R + y))))) =
      Real.sqrt (R / (R + y)) := by
  have he : Real.exp (q * y) * Real.exp (q * R) * Real.exp (-(q * (R + y))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show q * y + q * R + -(q * (R + y)) = 0 by ring,
      Real.exp_zero]
  have hs : Real.sqrt (2 * q * R / Real.pi) * Real.sqrt (Real.pi / (2 * (q * (R + y)))) =
      Real.sqrt (R / (R + y)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  calc
    _ = (Real.sqrt (2 * q * R / Real.pi) * Real.sqrt (Real.pi / (2 * (q * (R + y))))) *
        (Real.exp (q * y) * Real.exp (q * R) * Real.exp (-(q * (R + y)))) := by ring
    _ = _ := by rw [he, hs, mul_one]

theorem radial_factor_error {R y : ℝ} (hR : 0 < R) (hy : 0 ≤ y) :
    Real.sqrt (R / (R + y)) ≤ 1 ∧ |Real.sqrt (R / (R + y)) - 1| ≤ y / (R + y) := by
  have hu := add_pos_of_pos_of_nonneg hR hy
  have h : Real.sqrt (R / (R + y)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact (div_le_one hu).mpr (le_add_of_nonneg_right hy)⟩
  refine ⟨h, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have he : R / (R + y) + y / (R + y) = 1 := by rw [← add_div, div_self hu.ne']
  have hb := mul_le_of_le_one_left (Real.sqrt_nonneg (R / (R + y))) h
  rw [← sq, Real.sq_sqrt (by positivity)] at hb
  linarith only [he, hb]

/-- At fixed y this gives the O(1/R) Bessel correction. The actual
right hand side is bounded uniformly even for y arbitrarily large. -/
theorem shifted_value_comparison {q R y : ℝ} (hq : 0 < q) (hR : 0 < R)
    (hy : 0 ≤ y) (hx : 2 ≤ q * (R + y)) (ν : Fin 2) :
    |Real.exp (q * y) * (Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) *
      ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)) - 1| ≤
        (2 / q + y) / (R + y) := by
  let x : Ioi (0 : ℝ) := ⟨q * (R + y), mul_pos hq (add_pos_of_pos_of_nonneg hR hy)⟩
  let L := Real.sqrt (Real.pi / (2 * (x : ℝ))) * Real.exp (-(x : ℝ))
  let A := Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R)
  let F := ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)
  have he : Real.exp (q * y) * (A * L) = Real.sqrt (R / (R + y)) :=
    leading_radial_factor q R y hq hR hy
  have hv : |F - L| ≤ 2 / (x : ℝ) * L := by
    fin_cases ν
    · simpa only [F, L, x, pow_zero, one_mul, K_zero_eq_integral] using (K_gaussian_relative x hx).1
    · simpa only [F, L, x, pow_one, K_one_eq_integral] using (K_gaussian_relative x hx).2
  obtain ⟨hp, hpe⟩ := radial_factor_error hR hy
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    |Real.exp (q * y) * (A * F) - 1| ≤
        |Real.exp (q * y) * (A * F) - Real.exp (q * y) * (A * L)| +
        |Real.exp (q * y) * (A * L) - 1| := abs_sub_le _ _ _
    _ ≤ 2 / (x : ℝ) + y / (R + y) := by
      refine add_le_add ?_ (by rw [he]; exact hpe)
      rw [← mul_sub, ← mul_sub, abs_mul, Real.abs_exp, abs_mul, abs_of_nonneg ha]
      calc
        _ ≤ Real.exp (q * y) * (A * (2 / (x : ℝ) * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv ha) (Real.exp_pos _).le
        _ = 2 / (x : ℝ) * (Real.exp (q * y) * (A * L)) := by ring
        _ ≤ _ := by rw [he]; exact mul_le_of_le_one_right (div_nonneg (by norm_num) x.property.le) hp
    _ = _ := by rw [add_div, div_div]

end GiantVortex.ModifiedBessel
end
