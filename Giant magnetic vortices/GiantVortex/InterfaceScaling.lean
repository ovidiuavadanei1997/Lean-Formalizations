module

public import GiantVortex.Frozen.InterfaceSolutionV1
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

namespace GiantVortex

private theorem deriv_rescale (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (a b x : ℝ) :
    deriv (fun y => a * f (b * y)) x = a * (deriv f (b * x) * b) := by
  have h := (((hf (b * x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul b)).const_mul a).deriv
  simpa only [Function.comp_def, mul_one] using h

private theorem second_deriv_rescale (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (a b x : ℝ) :
    deriv (deriv (fun y => a * f (b * y))) x =
      a * b ^ 2 * deriv (deriv f) (b * x) := by
  have hfirst : deriv (fun y => a * f (b * y)) =
      (fun y => a * (deriv f (b * y) * b)) :=
    funext (fun y => deriv_rescale f (hf.differentiable (by norm_num)) a b y)
  rw [hfirst]
  have h := ((((hf.differentiable_deriv_two (b * x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul b)).mul_const b).const_mul a).deriv
  calc
    deriv (fun y => a * (deriv f (b * y) * b)) x =
        a * ((deriv (deriv f) (b * x) * b) * b) := by
      simpa only [Function.comp_def, mul_one] using h
    _ = a * b ^ 2 * deriv (deriv f) (b * x) := by ring

/-- The CHMO-to-interface change of variables, conditional on actual classical
profiles and their normalized affine limit. The affine condition is stronger
than the derivative limit printed in `eq:CHMObc` and must be supplied separately.
No existence, uniqueness, or monotonicity is asserted by this conversion. -/
theorem interfaceSolution_of_normalized_chmo
    (β : Set.Ioo (0 : ℝ) 4) (Ψ A : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hΨode : ∀ X : ℝ, deriv (deriv Ψ) X =
      (β : ℝ) / 2 * Ψ X * (Ψ X ^ 2 - 1 + A X ^ 2))
    (hAode : ∀ X : ℝ, deriv (deriv A) X = Ψ X ^ 2 * A X)
    (hΨleft : Tendsto Ψ atBot (𝓝 1))
    (hAleft : Tendsto A atBot (𝓝 0))
    (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAaffine : Tendsto (fun X : ℝ => A X - X / Real.sqrt 2) atTop (𝓝 0)) :
    InterfaceSolution β
      ((fun y => Ψ (-Real.sqrt 2 * y)),
        (fun y => Real.sqrt (β : ℝ) * A (-Real.sqrt 2 * y))) := by
  have hs₂ : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsβ : Real.sqrt (β : ℝ) ^ 2 = (β : ℝ) := Real.sq_sqrt β.property.1.le
  have hs₂pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hneg : -Real.sqrt (2 : ℝ) < 0 := neg_neg_of_pos hs₂pos
  have hbot : Tendsto (fun y : ℝ => -Real.sqrt 2 * y) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg hneg
  have htop : Tendsto (fun y : ℝ => -Real.sqrt 2 * y) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hneg
  have hscale : ContDiff ℝ 2 (fun y : ℝ => -Real.sqrt 2 * y) :=
    contDiff_const.mul contDiff_id
  unfold InterfaceSolution
  dsimp only [Prod.fst, Prod.snd]
  refine ⟨hΨ.comp hscale, contDiff_const.mul (hA.comp hscale), ?_, ?_,
    hΨright.comp hbot, ?_, hΨleft.comp htop, ?_⟩
  · intro y
    have hsecond : deriv (deriv (fun z => Ψ (-Real.sqrt 2 * z))) y =
        2 * deriv (deriv Ψ) (-Real.sqrt 2 * y) := by
      simpa only [one_mul, neg_sq, hs₂] using
        second_deriv_rescale Ψ hΨ 1 (-Real.sqrt 2) y
    rw [hsecond, hΨode]
    simp only [mul_pow, hsβ]
    ring
  · intro y
    rw [second_deriv_rescale A hA, hAode]
    simp only [neg_sq, hs₂]
    ring
  · have heq :
        (fun y : ℝ => Real.sqrt (β : ℝ) * A (-Real.sqrt 2 * y) +
          Real.sqrt (β : ℝ) * y) =
        (fun y : ℝ => Real.sqrt (β : ℝ) *
          (A (-Real.sqrt 2 * y) - (-Real.sqrt 2 * y) / Real.sqrt 2)) := by
      funext y
      field_simp [ne_of_gt hs₂pos]
      ring
    rw [heq]
    simpa only [Function.comp_def, mul_zero] using
      (hAaffine.comp hbot).const_mul (Real.sqrt (β : ℝ))
  · simpa only [Function.comp_def, mul_zero] using
      (hAleft.comp htop).const_mul (Real.sqrt (β : ℝ))

end GiantVortex

end
