module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.NormalizedLogSlopeTail
public import GiantVortex.GaussianLogSlope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual scalar profile's cubic log-slope bound integrates to the
manuscript's quadratic relative-value error with the same positive constant. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem actual_relative_tail_error (β : Ioo (0 : ℝ) 4) {L A C : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hC : 0 < C)
    (ht : Tendsto (fun η : ℝ => (interfaceOrbit β).1 (-η) /
      (A * (η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2)))) atTop (𝓝 1))
    (hb : ∀ η ∈ Ici L, (interfaceOrbit β).1 (-η) /
      (A * (η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2))) ≤ 12 / 7)
    (hlog : ∀ η ∈ Ici L,
      |(-deriv (interfaceOrbit β).1 (-η)) / (interfaceOrbit β).1 (-η) -
        ((sqrt (β : ℝ) - 1) / (2 * η) - sqrt (β : ℝ) * η)| ≤ C / η ^ 3)
    {η : ℝ} (hη : L ≤ η) :
    |(interfaceOrbit β).1 (-η) /
      (A * (η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2))) - 1| ≤ C / η ^ 2 := by
  have hU : InterfaceSolution β (interfaceOrbit β) := ((interfaceOrbit_characterization β).1 _).mpr rfl
  let k := sqrt (β : ℝ)
  let a := (k - 1) / 2
  let f := fun y => (interfaceOrbit β).1 (-y) / A
  let fp := fun y => -deriv (interfaceOrbit β).1 (-y) / A
  let g := fun y : ℝ => y ^ a * exp (-k * y ^ 2 / 2)
  let gp := fun y => (a / y - k * y) * g y
  have hf : ∀ y ∈ Ici L, HasDerivWithinAt f (fp y) (Ici L) y := fun y _ => by
    simpa only [f, fp, Function.comp_def, id_eq, mul_neg, mul_one] using
      (((hU.1.differentiable (by norm_num) (-y)).hasDerivAt.comp y (hasDerivAt_id y).neg).div_const A).hasDerivWithinAt
  have hg : ∀ y ∈ Ici L, HasDerivWithinAt g (gp y) (Ici L) y := fun y hy =>
    (GaussianLogSlope.hasDerivAt_model a k (hL.trans_le hy)).hasDerivWithinAt
  have hgpos : ∀ y ∈ Ici L, 0 < g y := fun y hy =>
    mul_pos (rpow_pos_of_pos (hL.trans_le hy) _) (exp_pos _)
  have hgc : ContinuousOn g (Ici L) := fun y hy => (hg y hy).continuousWithinAt
  have hgp : ContinuousOn gp (Ici L) :=
    ((continuousOn_const.div continuousOn_id (fun y hy => (hL.trans_le hy).ne')).sub
      (continuousOn_const.mul continuousOn_id)).mul hgc
  have hfp : ContinuousOn fp (Ici L) :=
    ((hU.1.differentiable_deriv_two.continuous.comp continuous_neg).neg.div_const A).continuousOn
  have hrelative := NormalizedLogSlopeTail.relative_error_le hL hf hg hfp hgp
    (fun y _ => div_pos ((interfaceOrbit_characterization β).2.1 (-y)).1 hA) hgpos
    (fun y hy => by simpa only [f, g, a, k, div_div] using hb y hy)
    (fun y hy => by
      dsimp only [fp, f, gp]
      rw [div_div_div_cancel_right₀ hA.ne', mul_div_cancel_right₀ _ (hgpos y hy).ne']
      simpa only [a, k, div_div] using hlog y hy)
    (by simpa only [f, g, a, k, div_div] using ht) hη
  have herror : |(interfaceOrbit β).1 (-η) / (A * g η) - 1| ≤
      ((12 / 7 : ℝ) * C) / (2 * η ^ 2) := by
    simpa only [f, div_div] using hrelative
  exact herror.trans (calc
    ((12 / 7 : ℝ) * C) / (2 * η ^ 2) = (6 / 7 : ℝ) * (C / η ^ 2) := by ring
    _ ≤ 1 * (C / η ^ 2) := mul_le_mul_of_nonneg_right (by norm_num)
      (div_nonneg hC.le (sq_nonneg η))
    _ = C / η ^ 2 := one_mul _)

end GiantVortex.InterfaceWKB
end
