module

public import GiantVortex.CoreWKBModelAction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! The action correction is differentiated as an actual integral function. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem action_correction_contDiffOn {L M b β : ℝ} {p : ℝ → ℝ}
    (hL : 0 < L) (hLM : L < M) (hp : ContDiffOn ℝ 1 p (Icc L M)) :
    ContDiffOn ℝ 1
      (fun t => FiniteWeber.action p L t - (b / 2 * (t ^ 2 - L ^ 2) -
        β / (2 * b) * (Real.log t - Real.log L))) (Icc L M) :=
  ((FiniteWeber.contDiffOn_action p hLM hp).of_le (by norm_num)).sub
    (model_action_contDiffOn hL)

theorem action_correction_hasDerivWithinAt {L M b β x : ℝ} {p : ℝ → ℝ}
    (hL : 0 < L) (hb : 0 < b) (hp : ContinuousOn p (Icc L M)) (hx : x ∈ Icc L M) :
    HasDerivWithinAt
      (fun t => FiniteWeber.action p L t - (b / 2 * (t ^ 2 - L ^ 2) -
        β / (2 * b) * (Real.log t - Real.log L)))
      (p x - (b * x - β / (2 * b * x))) (Icc L M) x :=
  (FiniteWeber.hasDerivWithinAt_action p hp hx).sub
    (model_action_hasDerivAt hb (hL.trans_le hx.1)).hasDerivWithinAt

end GiantVortex.CoreWKB
end
