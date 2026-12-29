module

public import GiantVortex.CubicDerivativeTail
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A normalized positive ratio inherits a quadratic value error from its
actual cubic log-slope error and a proved ratio bound. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NormalizedLogSlopeTail

theorem relative_error_le {f fp g gp : ℝ → ℝ} {L B C : ℝ} (hL : 0 < L)
    (hf : ∀ x ∈ Ici L, HasDerivWithinAt f (fp x) (Ici L) x)
    (hg : ∀ x ∈ Ici L, HasDerivWithinAt g (gp x) (Ici L) x)
    (hfp : ContinuousOn fp (Ici L)) (hgp : ContinuousOn gp (Ici L))
    (hfpos : ∀ x ∈ Ici L, 0 < f x) (hgpos : ∀ x ∈ Ici L, 0 < g x)
    (hbound : ∀ x ∈ Ici L, f x / g x ≤ B)
    (hlog : ∀ x ∈ Ici L, |fp x / f x - gp x / g x| ≤ C / x ^ 3)
    (ht : Tendsto (fun x => f x / g x) atTop (𝓝 1)) {x : ℝ} (hx : L ≤ x) :
    |f x / g x - 1| ≤ (B * C) / (2 * x ^ 2) := by
  let r := fun y => f y / g y
  let rp := fun y => r y * (fp y / f y - gp y / g y)
  have hfc : ContinuousOn f (Ici L) := fun y hy => (hf y hy).continuousWithinAt
  have hgc : ContinuousOn g (Ici L) := fun y hy => (hg y hy).continuousWithinAt
  have hrc : ContinuousOn rp (Ici L) :=
    (hfc.div hgc (fun y hy => (hgpos y hy).ne')).mul
      ((hfp.div hfc (fun y hy => (hfpos y hy).ne')).sub
        (hgp.div hgc (fun y hy => (hgpos y hy).ne')))
  have hj : ∀ y ∈ Ici L, HasDerivWithinAt r (rp y) (Ici L) y := fun y hy =>
    ((hf y hy).div (hg y hy) (hgpos y hy).ne').congr_deriv (by
      dsimp only [rp, r]
      field_simp [(hfpos y hy).ne', (hgpos y hy).ne'])
  have hb : ∀ y ∈ Ici L, ‖rp y‖ ≤ (B * C) / y ^ 3 := fun y hy => calc
    ‖rp y‖ = r y * |fp y / f y - gp y / g y| := by
      dsimp only [rp]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (hfpos y hy) (hgpos y hy))]
    _ ≤ r y * (C / y ^ 3) := mul_le_mul_of_nonneg_left (hlog y hy)
      (div_pos (hfpos y hy) (hgpos y hy)).le
    _ ≤ B * (C / y ^ 3) := mul_le_mul_of_nonneg_right (hbound y hy)
      ((abs_nonneg _).trans (hlog y hy))
    _ = (B * C) / y ^ 3 := by ring
  exact CubicDerivativeTail.abs_sub_limit_le hL hj hrc hb ht hx

end GiantVortex.NormalizedLogSlopeTail
end
