module

public import GiantVortex.FiniteWeberModelEquation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! WKB model calculus on a closed ray, using the literal action from L. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB

theorem contDiffOn_action_on {p : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hp : Continuous p) (hp1 : ContDiffOn ℝ 1 p s) (L : ℝ) :
    ContDiffOn ℝ 2 (action p L) s := by
  exact (contDiffOn_succ_iff_derivWithin (n := 1) hs).2
    ⟨fun x _ => (hp.integral_hasStrictDerivAt L x).hasDerivAt.differentiableAt.differentiableWithinAt,
      by simp,
      hp1.congr (fun x hx =>
        (hp.integral_hasStrictDerivAt L x).hasDerivAt.hasDerivWithinAt.derivWithin (hs x hx))⟩

theorem contDiffOn_model_on {p : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hp : Continuous p) (hp2 : ContDiffOn ℝ 2 p s)
    (hp0 : ∀ x ∈ s, 0 < p x) (L σ c : ℝ) : ContDiffOn ℝ 2 (model p L σ c) s := by
  exact (contDiffOn_const.mul ((hp2.sqrt (fun x hx => (hp0 x hx).ne')).inv
    (fun x hx => (Real.sqrt_pos.mpr (hp0 x hx)).ne'))).mul
    (contDiffOn_const.mul (contDiffOn_action_on hs hp (hp2.of_le (by norm_num)) L)).exp

theorem hasDerivWithinAt_model_on {p : ℝ → ℝ} {s : Set ℝ} (hp : Continuous p)
    {x p' : ℝ} (hp0 : 0 < p x) (hpx : HasDerivWithinAt p p' s x) (L σ c : ℝ) :
    HasDerivWithinAt (model p L σ c)
      ((σ * p x - p' / (2 * p x)) * model p L σ c x) s x := by
  apply (((hasDerivWithinAt_inv_sqrt hpx hp0).const_mul c).mul
    (((hp.integral_hasStrictDerivAt L x).hasDerivAt.const_mul σ).exp.hasDerivWithinAt)).congr_deriv
  dsimp only [model, action]
  ring

theorem hasDerivWithinAt_model_jet_on {p p₁ : ℝ → ℝ} {s : Set ℝ}
    (hp : Continuous p) {x p₂ : ℝ} (hp0 : 0 < p x)
    (h₁ : HasDerivWithinAt p (p₁ x) s x) (h₂ : HasDerivWithinAt p₁ p₂ s x)
    (L σ c : ℝ) :
    HasDerivWithinAt
      (fun y => (σ * p y - p₁ y / (2 * p y)) * model p L σ c y)
      ((σ ^ 2 * p x ^ 2 + (3 / 4 : ℝ) * p₁ x ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * p₂ / p x) * model p L σ c x) s x := by
  apply (((h₁.const_mul σ).sub (h₂.div (h₁.const_mul 2) (mul_pos zero_lt_two hp0).ne')).mul
    (hasDerivWithinAt_model_on hp hp0 h₁ L σ c)).congr_deriv
  rw [← model_coefficient_identity (p x) (p₁ x) p₂ σ hp0.ne']
  dsimp only [Pi.sub_apply, Pi.div_apply]
  ring

end GiantVortex.TerminalWKB
end
