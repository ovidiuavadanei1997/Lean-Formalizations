module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The square-root momentum inherits a weighted affine error from the magnetic field. -/

public section
namespace GiantVortex.InterfaceWKB

theorem momentum_affine_error {p G β b η k A : ℝ}
    (hp : 0 ≤ p) (hG : 0 ≤ G) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hk : 0 < k)
    (hscale : k * η ≤ G) (hsq : p ^ 2 = G ^ 2 - β)
    (he : η * |G - b * η| ≤ A) :
    η * |p - b * η| ≤ β / k + A := by
  have hpG : p ≤ G := by nlinarith only [hp, hG, hβ, hsq]
  have hpg : η * (G - p) ≤ β / k := (le_div_iff₀ hk).mpr (by
    nlinarith only [hsq, mul_nonneg hp (sub_nonneg.mpr hpG),
      mul_le_mul_of_nonneg_right hscale (sub_nonneg.mpr hpG)])
  have ht : |p - b * η| ≤ |p - G| + |G - b * η| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (p - G) (G - b * η)
  nlinarith only [he, hpg, mul_le_mul_of_nonneg_left ht hη,
    congrArg (fun x : ℝ => η * x) (abs_of_nonpos (sub_nonpos.mpr hpG))]

end GiantVortex.InterfaceWKB
end
