module

public import GiantVortex.LinearAffineFixedPoint
import Mathlib.Tactic.Abel

/-! Comparison with genuine residuals at the two functions. This is the
fixed-window absorption used after truncating terminal Volterra equations. -/

public section
namespace GiantVortex.LinearAffineFixedPoint

theorem norm_sub_le_of_residual_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L L₀ : E →L[ℝ] E) (b x x₀ : E) {ε ε₀ : ℝ}
    (hL : ‖L‖ ≤ (1 / 2 : ℝ))
    (hx : ‖x - b - L x‖ ≤ ε) (hx₀ : ‖x₀ - b - L₀ x₀‖ ≤ ε₀) :
    ‖x - x₀‖ ≤ 2 * (ε + ε₀ + ‖L - L₀‖ * ‖x₀‖) := by
  have h := norm_sub_affine_fixedPoints_le L L₀
    (b + (x - b - L x)) (b + (x₀ - b - L₀ x₀)) x x₀ hL (by abel) (by abel)
  simp only [add_sub_add_left_eq_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hx hx₀)) le_rfl) zero_le_two)

end GiantVortex.LinearAffineFixedPoint
end
