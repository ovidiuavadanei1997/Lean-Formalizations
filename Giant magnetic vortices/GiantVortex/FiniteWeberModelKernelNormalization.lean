module

public import GiantVortex.FiniteWeberModels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positivity, product normalization, and genuine Wronskian of the literal models. -/

public section
open Set Real
open GiantVortex.FiniteWeber
namespace GiantVortex.FiniteWeberModelKernel

/-- Positive amplitude factors give a positive literal model. -/
theorem model_pos {p : ℝ → ℝ} {a σ c x : ℝ} (hc : 0 < c) (hp0 : 0 < p x) :
    0 < model p a σ c x := by
  exact mul_pos (mul_pos hc (inv_pos.mpr (Real.sqrt_pos.mpr hp0))) (Real.exp_pos _)

/-- The recessive/growing model product has the exact factor fixed in the source. -/
theorem model_recessive_growing_product {p : ℝ → ℝ} {a x : ℝ} (hp0 : 0 < p x) :
    model p a (-1) 1 x * model p a 1 (1 / 2) x = 1 / (2 * p x) := by
  simp only [model, one_mul, neg_one_mul, Real.exp_neg]
  field_simp [(Real.sqrt_pos.mpr hp0).ne', hp0.ne']
  rw [Real.sq_sqrt hp0.le]

/-- The actual within-interval model jets have unit Wronskian. -/
theorem model_wronskian {p : ℝ → ℝ} {a b x p' : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b))
    (hx : x ∈ Icc a b) (hp0 : 0 < p x)
    (hpx : HasDerivWithinAt p p' (Icc a b) x) :
    model p a (-1) 1 x * derivWithin (model p a 1 (1 / 2)) (Icc a b) x -
      derivWithin (model p a (-1) 1) (Icc a b) x * model p a 1 (1 / 2) x = 1 := by
  rw [(hasDerivWithinAt_model p 1 (1 / 2) hp hx hp0 hpx).derivWithin
    (uniqueDiffOn_Icc hab x hx),
    (hasDerivWithinAt_model p (-1) 1 hp hx hp0 hpx).derivWithin
      (uniqueDiffOn_Icc hab x hx)]
  calc
    model p a (-1) 1 x * ((1 * p x - p' / (2 * p x)) * model p a 1 (1 / 2) x) - ((-1 * p x - p' / (2 * p x)) * model p a (-1) 1 x) * model p a 1 (1 / 2) x =
      2 * p x * (model p a (-1) 1 x * model p a 1 (1 / 2) x) := by ring
    _ = 1 := by rw [model_recessive_growing_product hp0]; field_simp

end GiantVortex.FiniteWeberModelKernel
end
