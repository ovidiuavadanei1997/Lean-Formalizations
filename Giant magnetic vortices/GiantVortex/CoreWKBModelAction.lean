module

public import GiantVortex.FiniteWeberAction
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact finite-n quadratic-logarithmic action and its genuine jets. -/

public section
open Set MeasureTheory
namespace GiantVortex.CoreWKB

/-- The finite-n model action has exactly the leading symbol derivative. -/
theorem model_action_hasDerivAt {b β L x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => b / 2 * (t ^ 2 - L ^ 2) -
      β / (2 * b) * (Real.log t - Real.log L))
      (b * x - β / (2 * b * x)) x := by
  convert ((((hasDerivAt_id x).pow 2).sub_const (L ^ 2)).const_mul (b / 2)).sub
    (((Real.hasDerivAt_log hx.ne').sub_const (Real.log L)).const_mul (β / (2 * b))) using 1
  · rfl
  · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
    field_simp

/-- The model action is C¹ on any positive closed interval. -/
theorem model_action_contDiffOn {b β L T : ℝ} (hL : 0 < L) :
    ContDiffOn ℝ 1 (fun t : ℝ => b / 2 * (t ^ 2 - L ^ 2) -
      β / (2 * b) * (Real.log t - Real.log L)) (Icc L T) := by
  exact (contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_const)).sub
    (contDiffOn_const.mul ((contDiffOn_id.log
      (fun x hx => (hL.trans_le hx.1).ne')).sub contDiffOn_const))

/-- The leading true-overlap symbol integrates to the source's quadratic and
logarithmic action, with the exact finite-n coefficient b. -/
theorem integral_model_symbol {b β L η : ℝ} (hb : 0 < b) (hL : 0 < L) (hLη : L ≤ η) :
    (∫ s in L..η, b * s - β / (2 * b * s)) =
      b / 2 * (η ^ 2 - L ^ 2) - β / (2 * b) * Real.log (η / L) := by
  have hf : ContinuousOn (fun s : ℝ => b * s - β / (2 * b * s)) (Icc L η) :=
    (continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun s hs => mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') (hL.trans_le hs.1).ne'))
  have hderiv : ∀ s ∈ uIcc L η,
      HasDerivAt (fun t : ℝ => b / 2 * (t ^ 2 - L ^ 2) -
        β / (2 * b) * (Real.log t - Real.log L))
        (b * s - β / (2 * b * s)) s := by
    rw [uIcc_of_le hLη]
    exact fun s hs => model_action_hasDerivAt hb (hL.trans_le hs.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf.intervalIntegrable_of_Icc hLη)
  simpa only [sub_self, mul_zero, zero_sub, sub_zero, Real.log_div (hL.trans_le hLη).ne' hL.ne'] using h

end GiantVortex.CoreWKB
end
