module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local algebra in the giant vortex manuscript

These auxiliary identities certify individual algebraic steps, not the
analytical theorems which use them.
-/

public section

namespace GiantVortex.Algebra

theorem coupling_square (c p q v₁ v₂ : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    c * (q / p) * v₁ ^ 2 + c * (p / q) * v₂ ^ 2 - 2 * c * v₁ * v₂ =
      c * p * q * (v₁ / p - v₂ / q) ^ 2 := by
  field_simp [hp, hq]
  ring

theorem bps_surface_square (φ γ dφ dγ : ℝ) :
    dφ ^ 2 + (1 / 2 : ℝ) * dγ ^ 2 + γ ^ 2 * φ ^ 2 +
        (1 / 2 : ℝ) * (1 - φ ^ 2) ^ 2 =
      (dφ - γ * φ) ^ 2 + (1 / 2 : ℝ) * (dγ - (φ ^ 2 - 1)) ^ 2 +
        dγ * (φ ^ 2 - 1) + 2 * γ * φ * dφ := by
  ring

theorem energy_cutoff_cancel (β R M : ℝ) :
    β / 4 * (R - M) ^ 2 + R * (β / 2) * M - β / 4 * M ^ 2 =
      β / 4 * R ^ 2 := by
  ring

theorem virial_cutoff_cancel (β R M : ℝ) :
    β / 2 * (R - M) ^ 2 + R * β * M - β / 2 * M ^ 2 =
      β / 2 * R ^ 2 := by
  ring

end GiantVortex.Algebra

end
