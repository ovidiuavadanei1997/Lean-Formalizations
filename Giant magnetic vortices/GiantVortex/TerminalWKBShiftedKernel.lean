module

public import GiantVortex.TerminalWKBParameterKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal WKB kernel on the common right-ray operator carrier. -/

public section
open Set Real
namespace GiantVortex.TerminalWKB

@[expose] noncomputable def shiftedKernel (p E : ℝ → ℝ) (L : ℝ)
    (y : Ici L) (t : Ici (0 : ℝ)) : ℝ :=
  causalKernel p L y (L + t) * E (L + t)

theorem shiftedKernel_joint_continuous {A : Type*} [TopologicalSpace A]
    (p E : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hp0 : ∀ a x, p a x ≠ 0) (hE : Continuous (fun z : A × ℝ => E z.1 z.2)) (L : ℝ) :
    Continuous (fun z : A × (Ici L × Ici (0 : ℝ)) =>
      shiftedKernel (p z.1) (E z.1) L z.2.1 z.2.2) := by
  exact ((causalKernel_joint_continuous p hp hp0 L).comp
    (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_const.add (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))).mul
    (hE.comp (continuous_fst.prodMk
      (continuous_const.add (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))

theorem shiftedKernel_eq_zero {p E : ℝ → ℝ} {L : ℝ}
    (hp : Continuous p) (hp0 : ∀ x, 0 ≤ p x) (y : Ici L) (t : Ici (0 : ℝ))
    (ht : (t : ℝ) ≤ (y : ℝ) - L) : shiftedKernel p E L y t = 0 := by
  simp only [shiftedKernel,
    causalKernel_eq_zero (x := (y : ℝ)) (s := L + (t : ℝ))
      (monotone_action hp hp0 L (by linarith only [ht])), zero_mul]

theorem abs_shiftedKernel_le {p E : ℝ → ℝ} {L : ℝ}
    (y : Ici L) (t : Ici (0 : ℝ)) (hp : 0 < p (L + t)) :
    |shiftedKernel p E L y t| ≤ |E (L + t)| / (2 * p (L + t)) := by
  simpa only [shiftedKernel, abs_mul,
    abs_of_nonneg (causalKernel_bounds (L := L) (x := (y : ℝ)) hp).1,
    div_mul_eq_mul_div, one_mul] using
    mul_le_mul_of_nonneg_right (causalKernel_bounds (L := L) (x := (y : ℝ)) hp).2
      (abs_nonneg (E (L + t)))

theorem abs_shiftedKernel_le_cube {p E : ℝ → ℝ} {L C : ℝ}
    (y : Ici L) (t : Ici (0 : ℝ)) (hp : 0 < p (L + t))
    (hb : |E (L + t)| / p (L + t) ≤ C / (L + t) ^ 3) :
    |shiftedKernel p E L y t| ≤ (C / 2) / (L + t) ^ 3 := by
  exact (abs_shiftedKernel_le y t hp).trans (calc
    |E (L + t)| / (2 * p (L + t)) = (|E (L + t)| / p (L + t)) / 2 := by ring
    _ ≤ (C / (L + t) ^ 3) / 2 := div_le_div_of_nonneg_right hb zero_le_two
    _ = (C / 2) / (L + t) ^ 3 := by ring)

end GiantVortex.TerminalWKB
end
