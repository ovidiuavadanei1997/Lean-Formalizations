module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact finite-n powers and normalization in the core Weber profile. -/

public section
namespace GiantVortex.CoreWKB

theorem model_power_identity {b β L x : ℝ} (hb : 0 < b) (hL : 0 < L) (hx : 0 < x) :
    (Real.sqrt x)⁻¹ *
      Real.exp (-(b / 2 * (x ^ 2 - L ^ 2) - β / (2 * b) * (Real.log x - Real.log L))) =
      Real.exp (b * L ^ 2 / 2) * L ^ (-β / (2 * b)) *
        x ^ ((β / b - 1) / 2) * Real.exp (-b * x ^ 2 / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ← Real.exp_neg,
    Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hx]
  simp only [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The exact finite-radius normalization is preserved through all three
prefactors; the coefficient A may have either sign. -/
theorem prefactor_model_identity {R b β L x p S A : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hL : 0 < L) (hx : 0 < x) (hxR : x < R) (hp : 0 < p) :
    let m := b / 2 * (x ^ 2 - L ^ 2) - β / (2 * b) * (Real.log x - Real.log L)
    ((Real.sqrt R)⁻¹ * A * (Real.sqrt b)⁻¹ * Real.exp (b * L ^ 2 / 2) *
      L ^ (-β / (2 * b)) * x ^ ((β / b - 1) / 2) * Real.exp (-b * x ^ 2 / 2)) *
      Real.sqrt (R / (R - x)) * Real.sqrt (b * x / p) * Real.exp (-(S - m)) =
        (Real.sqrt (R - x))⁻¹ * A * (Real.sqrt p)⁻¹ * Real.exp (-S) := by
  let m := b / 2 * (x ^ 2 - L ^ 2) - β / (2 * b) * (Real.log x - Real.log L)
  have he := model_power_identity (β := β) hb hL hx
  have he' : Real.exp (-m) * Real.exp (-(S - m)) = Real.exp (-S) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hr0 := (Real.sqrt_pos.mpr (sub_pos.mpr hxR)).ne'
  have hR0 := (Real.sqrt_pos.mpr hR).ne'
  have hb0 := (Real.sqrt_pos.mpr hb).ne'
  have hx0 := (Real.sqrt_pos.mpr hx).ne'
  have hp0 := (Real.sqrt_pos.mpr hp).ne'
  change _ * Real.sqrt (R / (R - x)) * Real.sqrt (b * x / p) * Real.exp (-(S - m)) = _
  calc
    _ = ((Real.sqrt R)⁻¹ * A * (Real.sqrt b)⁻¹ *
        Real.sqrt (R / (R - x)) * Real.sqrt (b * x / p)) *
        (Real.exp (b * L ^ 2 / 2) * L ^ (-β / (2 * b)) *
          x ^ ((β / b - 1) / 2) * Real.exp (-b * x ^ 2 / 2)) * Real.exp (-(S - m)) := by ring
    _ = ((Real.sqrt R)⁻¹ * A * (Real.sqrt b)⁻¹ *
        Real.sqrt (R / (R - x)) * Real.sqrt (b * x / p) * (Real.sqrt x)⁻¹) *
        (Real.exp (-m) * Real.exp (-(S - m))) := by rw [← he]; ring
    _ = ((Real.sqrt R)⁻¹ * A * (Real.sqrt b)⁻¹ *
        Real.sqrt (R / (R - x)) * Real.sqrt (b * x / p) * (Real.sqrt x)⁻¹) *
        Real.exp (-S) := by rw [he']
    _ = _ := by
      rw [Real.sqrt_div hR.le, Real.sqrt_div (mul_pos hb hx).le, Real.sqrt_mul hb.le]
      field_simp

end GiantVortex.CoreWKB
end
