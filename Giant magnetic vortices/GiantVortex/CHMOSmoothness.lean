module

public import GiantVortex.CHMOIVP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Smoothness of actual global CHMO solutions

The actual polynomial state field is smooth. A supplied global integral
curve therefore gains one derivative at each finite order. Both profiles of
an actual classical CHMO pair are then smooth, with no extra regularity
premise on their state or on the field.
-/

public section

open scoped ContDiff

namespace GiantVortex.CHMOSmoothness

/-- Smoothness of the literal four-coordinate polynomial field. -/
theorem contDiff_infty_vectorField (κ : ℝ) : ContDiff ℝ ∞ (CHMOIVP.vectorField κ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z 1)
    fun_prop
  · change ContDiff ℝ ∞
      (fun z : Fin 4 → ℝ => κ ^ 2 * z 0 * (z 0 ^ 2 - 1 + z 2 ^ 2))
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z 3)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z 0 ^ 2 * z 2)
    fun_prop

/-- Every supplied actual global state curve is smooth. Compatibility,
existence, and field regularity are not additional hypotheses. -/
theorem contDiff_infty_stateCurve {κ : ℝ} {W : ℝ → (Fin 4 → ℝ)}
    (hW : ∀ x, HasDerivAt W (CHMOIVP.vectorField κ (W x)) x) : ContDiff ℝ ∞ W := by
  have hd : deriv W = fun x => CHMOIVP.vectorField κ (W x) :=
    funext fun x => (hW x).deriv
  have hdiff : Differentiable ℝ W := fun x => (hW x).differentiableAt
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hdiff, by simp, ?_⟩
    rw [hd]
    exact ((contDiff_infty.mp (contDiff_infty_vectorField κ)) n).comp ih

/-- A supplied classical pair satisfying both global equations is C∞. -/
theorem contDiff_infty_profiles (κ : ℝ) (Ψ A : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x) :
    ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ A := by
  have hs := contDiff_infty_stateCurve (CHMOIVP.state_hasDerivAt κ Ψ A hΨ hA hode)
  exact ⟨contDiff_pi.mp hs 0, contDiff_pi.mp hs 2⟩

/-- Every finite differentiability order is a consequence of the actual
classical equations, with the order quantified before the supplied profiles. -/
theorem contDiff_profiles_nat (n : ℕ) (κ : ℝ) (Ψ A : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x) :
    ContDiff ℝ n Ψ ∧ ContDiff ℝ n A := by
  obtain ⟨hΨsmooth, hAsmooth⟩ := contDiff_infty_profiles κ Ψ A hΨ hA hode
  exact ⟨contDiff_infty.mp hΨsmooth n, contDiff_infty.mp hAsmooth n⟩

end GiantVortex.CHMOSmoothness

end
