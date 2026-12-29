module

public import GiantVortex.FiniteWeberModels
public import GiantVortex.FiniteWeberModelAlgebra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The exact second-order equation satisfied by either WKB model. -/

public section
open Set MeasureTheory
namespace GiantVortex.FiniteWeber

theorem hasDerivWithinAt_model_jet {a b x p₂ : ℝ}
    (p p₁ : ℝ → ℝ) (σ c : ℝ) (hp : ContinuousOn p (Icc a b))
    (hx : x ∈ Icc a b) (hp0 : 0 < p x)
    (h₁ : HasDerivWithinAt p (p₁ x) (Icc a b) x)
    (h₂ : HasDerivWithinAt p₁ p₂ (Icc a b) x) :
    HasDerivWithinAt
      (fun y => (σ * p y - p₁ y / (2 * p y)) * model p a σ c y)
      ((σ ^ 2 * p x ^ 2 + (3 / 4 : ℝ) * p₁ x ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * p₂ / p x) * model p a σ c x) (Icc a b) x := by
  convert (((h₁.const_mul σ).sub
    (h₂.div (h₁.const_mul 2) (mul_pos zero_lt_two hp0).ne')).mul
      (hasDerivWithinAt_model p σ c hp hx hp0 h₁)) using 1
  rw [← model_coefficient_identity (p x) (p₁ x) p₂ σ hp0.ne']
  dsimp only [Pi.sub_apply, Pi.div_apply]
  ring

theorem derivWithin_model {a b x : ℝ} (p : ℝ → ℝ) (σ c : ℝ) (hab : a < b)
    (hp : DifferentiableOn ℝ p (Icc a b)) (hx : x ∈ Icc a b) (hp0 : 0 < p x) :
    derivWithin (model p a σ c) (Icc a b) x =
      (σ * p x - derivWithin p (Icc a b) x / (2 * p x)) * model p a σ c x := by
  exact (hasDerivWithinAt_model p σ c hp.continuousOn hx hp0
    (hp x hx).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab x hx)

theorem derivWithin_model_jet {a b x : ℝ} (p : ℝ → ℝ) (σ c : ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hx : x ∈ Icc a b) :
    derivWithin (derivWithin (model p a σ c) (Icc a b)) (Icc a b) x =
      (σ ^ 2 * p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x) *
        model p a σ c x := by
  have hd := hp.differentiableOn (by norm_num)
  have hd₁ := (hp.derivWithin (uniqueDiffOn_Icc hab) (m := 1)
    (by norm_num)).differentiableOn (by norm_num)
  have hfirst : EqOn (derivWithin (model p a σ c) (Icc a b))
      (fun y => (σ * p y - derivWithin p (Icc a b) y / (2 * p y)) * model p a σ c y)
      (Icc a b) := fun y hy => derivWithin_model p σ c hab hd hy (hp0 y hy)
  exact (derivWithin_congr hfirst (hfirst hx)).trans
    ((hasDerivWithinAt_model_jet p (derivWithin p (Icc a b)) σ c hp.continuousOn hx
      (hp0 x hx) (hd x hx).hasDerivWithinAt (hd₁ x hx).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc hab x hx))

end GiantVortex.FiniteWeber
end
