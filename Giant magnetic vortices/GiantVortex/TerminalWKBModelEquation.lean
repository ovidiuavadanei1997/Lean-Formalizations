module

public import GiantVortex.TerminalWKBModel
public import GiantVortex.FiniteWeberCorrectionCalculus
public import GiantVortex.FiniteWeberCorrectionAlgebra
import Mathlib.Tactic.NormNum

/-! Genuine within-domain derivatives of the limiting WKB model and correction. -/

public section
open Set
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberCorrection
namespace GiantVortex.TerminalWKB

theorem derivWithin_model_on {p : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hp : Continuous p) (hd : DifferentiableOn ℝ p s)
    {x : ℝ} (hx : x ∈ s) (hp0 : 0 < p x) (L σ c : ℝ) :
    derivWithin (model p L σ c) s x =
      (σ * p x - derivWithin p s x / (2 * p x)) * model p L σ c x := by
  exact (hasDerivWithinAt_model_on hp hp0 (hd x hx).hasDerivWithinAt L σ c).derivWithin (hs x hx)

theorem derivWithin_model_jet_on {p : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hp : Continuous p) (hp2 : ContDiffOn ℝ 2 p s) (hp0 : ∀ y ∈ s, 0 < p y)
    {x : ℝ} (hx : x ∈ s) (L σ c : ℝ) :
    derivWithin (derivWithin (model p L σ c) s) s x =
      (σ ^ 2 * p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p s x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p s) s x / p x) * model p L σ c x := by
  have hd : EqOn (derivWithin (model p L σ c) s)
      (fun y => (σ * p y - derivWithin p s y / (2 * p y)) * model p L σ c y) s :=
    fun y hy => derivWithin_model_on hs hp (hp2.differentiableOn (by norm_num)) hy (hp0 y hy) L σ c
  exact (derivWithin_congr hd (hd hx)).trans
    ((hasDerivWithinAt_model_jet_on hp (hp0 x hx)
      (hp2.differentiableOn (by norm_num) x hx).hasDerivWithinAt
      ((hp2.derivWithin hs (m := 1) (by norm_num)).differentiableOn (by norm_num) x hx).hasDerivWithinAt
      L σ c).derivWithin (hs x hx))

theorem corrected_model_ode_on {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {p w E : ℝ → ℝ} (hp : Continuous p) (hp2 : ContDiffOn ℝ 2 p s)
    (hp0 : ∀ x ∈ s, 0 < p x) (hw : ContDiffOn ℝ 2 w s) (L σ c : ℝ)
    (hσ : σ ^ 2 = 1)
    (hω : ∀ x ∈ s, derivWithin (derivWithin w s) s x =
      E x * (1 + w x) + (-2 * σ * p x + derivWithin p s x / p x) * derivWithin w s x)
    {x : ℝ} (hx : x ∈ s) :
    derivWithin (derivWithin (fun y => model p L σ c y * (1 + w y)) s) s x =
      (p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p s x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p s) s x / p x + E x) *
          (model p L σ c x * (1 + w x)) := by
  rw [second_derivWithin_mul_one_add hs (contDiffOn_model_on hs hp hp2 hp0 L σ c) hw hx,
    derivWithin_model_jet_on hs hp hp2 hp0 hx L σ c, hσ, one_mul,
    derivWithin_model_on hs hp (hp2.differentiableOn (by norm_num)) hx (hp0 x hx) L σ c,
    hω x hx]
  exact correction_transport_cancellation σ (p x) (derivWithin p s x) _ (E x)
    (model p L σ c x) (w x) (derivWithin w s x) (hp0 x hx).ne'

end GiantVortex.TerminalWKB
end
