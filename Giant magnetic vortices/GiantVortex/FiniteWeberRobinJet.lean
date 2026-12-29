module

public import GiantVortex.FiniteWeberModelEquation
public import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The growing frame's exact initial Robin normalization determines its
endpoint logarithmic slope, and hence controls both growing endpoint jets. -/

public section
open Set
namespace GiantVortex.FiniteWeber

theorem growing_robin_jet {p g : ℝ → ℝ} {L T : ℝ}
    (hLT : L < T) (hp : ContDiffOn ℝ 2 p (Icc L T))
    (hp0 : ∀ x ∈ Icc L T, 0 < p x)
    (hRobin : derivWithin g (Icc L T) L * model p L 1 (1 / 2) L =
      g L * derivWithin (model p L 1 (1 / 2)) (Icc L T) L) :
    derivWithin g (Icc L T) L = g L * (p L - derivWithin p (Icc L T) L / (2 * p L)) := by
  have hx : L ∈ Icc L T := ⟨le_rfl, hLT.le⟩
  have hG : model p L 1 (1 / 2) L ≠ 0 :=
    (FiniteWeberModelKernel.model_pos (by norm_num) (hp0 L hx)).ne'
  apply mul_right_cancel₀ hG
  rw [hRobin, derivWithin_model p 1 (1 / 2) hLT (hp.differentiableOn (by norm_num)) hx (hp0 L hx)]
  ring

theorem growing_robin_abs_jets {p g : ℝ → ℝ} {L T : ℝ}
    (hLT : L < T) (hp : ContDiffOn ℝ 2 p (Icc L T))
    (hp0 : ∀ x ∈ Icc L T, 0 < p x)
    (hRobin : derivWithin g (Icc L T) L * model p L 1 (1 / 2) L =
      g L * derivWithin (model p L 1 (1 / 2)) (Icc L T) L) :
    |g L| + |derivWithin g (Icc L T) L| =
      |g L| * (1 + |p L - derivWithin p (Icc L T) L / (2 * p L)|) := by
  rw [growing_robin_jet hLT hp hp0 hRobin, abs_mul]
  ring

end GiantVortex.FiniteWeber
end
