module

public import GiantVortex.CoreWKBModelAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact relation between the limiting Weber coefficient and the physical scalar tail normalization. -/

public section
namespace GiantVortex.InterfaceWKB

theorem limiting_coefficient_identity {φ d C b β L : ℝ}
    (hb : 0 < b) (hL : 0 < L) (hd : d ≠ 0) (hC : C ≠ 0) (hβ : β = b ^ 2) :
    (φ / d * (Real.sqrt b)⁻¹ * Real.exp (b * L ^ 2 / 2) * L ^ (-β / (2 * b))) / C =
      (φ / (C * L ^ ((b - 1) / 2) * Real.exp (-b * L ^ 2 / 2))) /
        (d * Real.sqrt (b * L)) := by
  have hβdiv : β / b = b := (div_eq_iff hb.ne').mpr (by simpa only [pow_two] using hβ)
  have hpower : (Real.sqrt L)⁻¹ = Real.exp (b * L ^ 2 / 2) * L ^ (-β / (2 * b)) *
      L ^ ((b - 1) / 2) * Real.exp (-b * L ^ 2 / 2) := by
    simpa only [sub_self, mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one, hβdiv] using
      CoreWKB.model_power_identity (β := β) hb hL hL
  have hfactor : Real.exp (b * L ^ 2 / 2) * L ^ (-β / (2 * b)) =
      (Real.sqrt L)⁻¹ / (L ^ ((b - 1) / 2) * Real.exp (-b * L ^ 2 / 2)) :=
    (eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hL _).ne' (Real.exp_ne_zero _))).mpr
      (by simpa only [mul_assoc] using hpower.symm)
  calc
    _ = (φ / d * (Real.sqrt b)⁻¹ / C) *
        (Real.exp (b * L ^ 2 / 2) * L ^ (-β / (2 * b))) := by ring
    _ = (φ / d * (Real.sqrt b)⁻¹ / C) *
        ((Real.sqrt L)⁻¹ / (L ^ ((b - 1) / 2) * Real.exp (-b * L ^ 2 / 2))) := congrArg _ hfactor
    _ = _ := by
      rw [Real.sqrt_mul hb.le]
      field_simp [hd, hC, (Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hL).ne',
        (Real.rpow_pos_of_pos hL ((b - 1) / 2)).ne', Real.exp_ne_zero]

end GiantVortex.InterfaceWKB
end
