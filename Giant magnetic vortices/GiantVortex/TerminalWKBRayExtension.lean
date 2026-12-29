module

public import GiantVortex.TerminalWKBModel
import Mathlib.Tactic.NormNum

/-! Constant extension to the left preserves every literal right-ray jet and action. -/

public section
open scoped ContDiff
open Set MeasureTheory
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB

@[expose] noncomputable def rightExtension (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (max L x)

theorem rightExtension_eq {L x : ℝ} (f : ℝ → ℝ) (hx : L ≤ x) :
    rightExtension L f x = f x := by
  simp only [rightExtension, max_eq_right hx]

theorem continuous_rightExtension {L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ici L)) :
    Continuous (rightExtension L f) := by
  exact hf.comp_continuous (continuous_const.max continuous_id) (fun _ => le_max_left _ _)

theorem contDiffOn_rightExtension {L : ℝ} {f : ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (Ici L)) : ContDiffOn ℝ n (rightExtension L f) (Ici L) := by
  exact hf.congr (fun _ hx => rightExtension_eq f hx)

theorem rightExtension_pos {L : ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ Ici L, 0 < f x) (x : ℝ) :
    0 < rightExtension L f x := by
  exact hf (max L x) (le_max_left _ _)

theorem derivWithin_rightExtension {L x : ℝ} (f : ℝ → ℝ) (hx : L ≤ x) :
    derivWithin (rightExtension L f) (Ici L) x = derivWithin f (Ici L) x := by
  exact derivWithin_congr (fun _ hy => rightExtension_eq f hy) (rightExtension_eq f hx)

theorem second_derivWithin_rightExtension {L x : ℝ} (f : ℝ → ℝ) (hx : L ≤ x) :
    derivWithin (derivWithin (rightExtension L f) (Ici L)) (Ici L) x =
      derivWithin (derivWithin f (Ici L)) (Ici L) x := by
  exact derivWithin_congr (fun _ hy => derivWithin_rightExtension f hy) (derivWithin_rightExtension f hx)

theorem action_rightExtension {L x : ℝ} (p : ℝ → ℝ) (hx : L ≤ x) :
    action (rightExtension L p) L x = action p L x := by
  exact intervalIntegral.integral_congr fun t ht =>
    rightExtension_eq p ((uIcc_of_le hx ▸ ht).1)

theorem model_rightExtension {L x : ℝ} (p : ℝ → ℝ) (hx : L ≤ x) (σ c : ℝ) :
    model (rightExtension L p) L σ c x = model p L σ c x := by
  simp only [model, rightExtension_eq p hx, action_rightExtension p hx]

end GiantVortex.TerminalWKB
end
