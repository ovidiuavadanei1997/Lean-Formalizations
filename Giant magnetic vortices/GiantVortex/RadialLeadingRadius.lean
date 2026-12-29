module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Normalization of the literal leading radius in Proposition 4.1. -/

public section
namespace GiantVortex.RadialLocalization

theorem reference_radius_pos {β n : ℝ} (hβ : 0 < β) (hn : 0 < n) :
    0 < Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt n := by
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.rpow_pos_of_pos hβ _)) (Real.sqrt_pos.mpr hn)

theorem reference_radius_sq {β n : ℝ} (hβ : 0 < β) (hn : 0 ≤ n) :
    (Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt n) ^ 2 =
      2 * n / Real.sqrt β := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt hn, ← Real.rpow_mul_natCast hβ.le]
  rw [show (-(1 : ℝ) / 4) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hβ.le, ← Real.sqrt_eq_rpow]
  ring

theorem reference_radius_le {b β n : ℝ} (hb : 0 < b) (hβ : b ≤ β) (hn : 0 ≤ n) :
    Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt n ≤
      Real.sqrt (2 / Real.sqrt b) * Real.sqrt n := by
  have hβpos : 0 < β := hb.trans_le hβ
  have hleft : 0 ≤ Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt n := by positivity
  have hright : 0 ≤ Real.sqrt (2 / Real.sqrt b) * Real.sqrt n := by positivity
  apply (sq_le_sq₀ hleft hright).mp
  rw [reference_radius_sq hβpos hn, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.sqrt b), Real.sq_sqrt hn]
  have h := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn)
    (Real.sqrt_pos.mpr hb) (Real.sqrt_le_sqrt hβ)
  convert h using 1; ring

theorem reference_energy_eq {β n R : ℝ} (hβ : 0 < β) (hn : 0 < n)
    (hR : R ^ 2 = 2 * n / Real.sqrt β) :
    n ^ 2 / R ^ 2 + β / 4 * R ^ 2 = Real.sqrt β * n := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  rw [hR]
  calc
    n ^ 2 / (2 * n / Real.sqrt β) + β / 4 * (2 * n / Real.sqrt β) =
        n ^ 2 / (2 * n / Real.sqrt β) + (Real.sqrt β) ^ 2 / 4 * (2 * n / Real.sqrt β) := by
          rw [Real.sq_sqrt hβ.le]
    _ = Real.sqrt β * n := by field_simp; ring

end GiantVortex.RadialLocalization
end
