module

public import GiantVortex.TerminalWKBModelEquation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The square-root amplitude curvature in the manuscript's literal WKB defect. -/

public section
open Set Real
namespace GiantVortex.TerminalWKB

theorem second_derivWithin_inv_sqrt {p : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : Continuous p) (hp2 : ContDiffOn ℝ 2 p s)
    (hp0 : ∀ x ∈ s, 0 < p x) {x : ℝ} (hx : x ∈ s) :
    derivWithin (derivWithin (fun t => (sqrt (p t))⁻¹) s) s x =
      ((3 / 4 : ℝ) * (derivWithin p s x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p s) s x / p x) * (sqrt (p x))⁻¹ := by
  have hz : FiniteWeber.model p 0 0 1 = fun t => (sqrt (p t))⁻¹ :=
    funext fun t => by simp only [FiniteWeber.model, zero_mul, exp_zero, one_mul, mul_one]
  simpa only [hz, zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_mul, zero_add] using
    derivWithin_model_jet_on hs hp hp2 hp0 hx 0 0 1

theorem sqrt_mul_second_derivWithin_inv_sqrt {p : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hp : Continuous p) (hp2 : ContDiffOn ℝ 2 p s)
    (hp0 : ∀ x ∈ s, 0 < p x) {x : ℝ} (hx : x ∈ s) :
    sqrt (p x) * derivWithin (derivWithin (fun t => (sqrt (p t))⁻¹) s) s x =
      (3 / 4 : ℝ) * (derivWithin p s x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p s) s x / p x := by
  exact (congrArg (fun z => sqrt (p x) * z)
    (second_derivWithin_inv_sqrt hs hp hp2 hp0 hx)).trans (by
      field_simp [(sqrt_pos.mpr (hp0 x hx)).ne'])

end GiantVortex.TerminalWKB
end
