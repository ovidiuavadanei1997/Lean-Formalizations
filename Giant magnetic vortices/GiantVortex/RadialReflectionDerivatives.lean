module

public import GiantVortex.RadialTranslatedEquations
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring

/-! Derivatives under the inward coordinate eta = R-r. -/

public section
open Set
namespace GiantVortex.RadialTranslationCalculus

theorem deriv_deriv_reflect (f : ℝ → ℝ) (R η : ℝ) :
    deriv (deriv (fun t => f (R - t))) η = deriv (deriv f) (R - η) := by
  have h : deriv (fun t => f (R - t)) = fun t => -deriv f (R - t) := funext (deriv_comp_const_sub f R)
  rw [h, deriv.fun_neg, deriv_comp_const_sub, neg_neg]

theorem deriv_weighted_reflect {a : ℝ → ℝ} {n R η : ℝ}
    (ha : ContDiffOn ℝ 2 a (Ioi 0)) (hu : 0 < R - η) :
    deriv (fun t => n / (R - t) * a (R - t)) η =
      n / (R - η) ^ 2 * a (R - η) - n / (R - η) * deriv a (R - η) := by
  have h := deriv_weighted_translate (n := n) (R := 0) (y := R - η) ha (by simpa using hu)
  simp only [zero_add] at h
  rw [deriv_comp_const_sub (fun r => n / r * a r) R η, h]
  ring

theorem reflected_gauge_equation {φ a : ℝ → ℝ} {n R η : ℝ}
    (ha : ContDiffOn ℝ 2 a (Ioi 0)) (hu : 0 < R - η)
    (heq : deriv (deriv a) (R - η) - (R - η)⁻¹ * deriv a (R - η) =
      2 * a (R - η) * (φ (R - η)) ^ 2) :
    let Γ : ℝ → ℝ := fun t => n / (R - t) * a (R - t)
    deriv (deriv Γ) η - (R - η)⁻¹ * deriv Γ η - (R - η)⁻¹ ^ 2 * Γ η =
      2 * Γ η * (φ (R - η)) ^ 2 := by
  dsimp only
  have h := translated_gauge_equation (n := n) (R := 0) (y := R - η) ha (by simpa only [zero_add] using hu) (by simpa only [zero_add] using heq)
  simp only [zero_add] at h
  rw [deriv_deriv_reflect (fun r => n / r * a r), deriv_comp_const_sub (fun r => n / r * a r)]
  simpa only [mul_neg, sub_neg_eq_add] using h

end GiantVortex.RadialTranslationCalculus
end
