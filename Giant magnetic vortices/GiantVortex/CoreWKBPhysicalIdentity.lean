module

public import GiantVortex.CoreWKBModelAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact reduction of the physical scalar to the finite-n Weber model. -/

public section
namespace GiantVortex.CoreWKB

theorem physical_five_factor_identity {R b β L x p S A B d g Φ e : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hL : 0 < L) (hx : 0 < x) (hxR : x < R) (hp : 0 < p)
    (hA : A ≠ 0) (hd0 : d ≠ 0)
    (hrep : Real.sqrt (R - x) * Φ = A * d + B * g)
    (hd : d = (Real.sqrt p)⁻¹ * Real.exp (-S) * (1 + e)) :
    let H := (Real.sqrt R)⁻¹ * A * (Real.sqrt b)⁻¹ * Real.exp (b * L ^ 2 / 2) *
      L ^ (-β / (2 * b)) * x ^ ((β / b - 1) / 2) * Real.exp (-b * x ^ 2 / 2)
    let E := S - (b / 2 * (x ^ 2 - L ^ 2) - β / (2 * b) * (Real.log x - Real.log L))
    Φ = H * Real.sqrt (R / (R - x)) * Real.sqrt (b * x / p) * Real.exp (-E) *
      (1 + e) * (1 + (B / A) * (g / d)) := by
  have hr0 := (Real.sqrt_pos.mpr (sub_pos.mpr hxR)).ne'
  have hsplit : A * d + B * g = A * d * (1 + (B / A) * (g / d)) := by
    field_simp
  have hφ : Φ = (Real.sqrt (R - x))⁻¹ * (A * d + B * g) := by
    rw [← hrep]
    field_simp
  dsimp only
  calc
    Φ = (Real.sqrt (R - x))⁻¹ * (A * d * (1 + (B / A) * (g / d))) := by rw [hφ, hsplit]
    _ = ((Real.sqrt (R - x))⁻¹ * A * (Real.sqrt p)⁻¹ * Real.exp (-S)) *
        (1 + e) * (1 + (B / A) * (g / d)) := by rw [hd]; ring
    _ = _ := by rw [prefactor_model_identity hR hb hL hx hxR hp]

end GiantVortex.CoreWKB
end
