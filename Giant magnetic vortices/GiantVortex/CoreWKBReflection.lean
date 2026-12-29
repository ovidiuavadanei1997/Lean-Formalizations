module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Reflection of the actual closed-window correction and its first derivative. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem reflected_correction {L M : ℝ} {f p : ℝ → ℝ} {a : ℝ}
    (hLM : L < M) (hf : ContDiffOn ℝ 1 f (Icc L M))
    (he : ∀ x ∈ Icc L M, |f x| + |derivWithin f (Icc L M) x| / p x ≤ a) :
    ContDiffOn ℝ 1 (fun y => f (-y)) (Icc (-M) (-L)) ∧
      ∀ y ∈ Icc (-M) (-L),
        |f (-y)| + |derivWithin (fun t => f (-t)) (Icc (-M) (-L)) y| / p (-y) ≤ a := by
  have hm : MapsTo (fun y : ℝ => -y) (Icc (-M) (-L)) (Icc L M) := by
    intro y hy
    exact ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  refine ⟨hf.comp contDiffOn_id.neg hm, ?_⟩
  intro y hy
  have hj := (hf.differentiableOn (by norm_num) (-y) (hm hy)).hasDerivWithinAt.comp y
    (hasDerivWithinAt_id y (Icc (-M) (-L))).neg hm
  have hj' : HasDerivWithinAt (fun t => f (-t))
      (-derivWithin f (Icc L M) (-y)) (Icc (-M) (-L)) y := by
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using hj
  rw [hj'.derivWithin (uniqueDiffOn_Icc (neg_lt_neg hLM) y hy), abs_neg]
  exact he (-y) (hm hy)

end GiantVortex.CoreWKB
end
