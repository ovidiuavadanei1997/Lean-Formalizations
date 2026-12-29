module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Genuine first derivatives of the two square-root prefactors. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem symbol_prefactor_hasDerivWithinAt {p : ℝ → ℝ} {I : Set ℝ}
    {b x pp : ℝ} (hb : 0 < b) (hx : 0 < x) (hp : 0 < p x)
    (hjet : HasDerivWithinAt p pp I x) :
    HasDerivWithinAt (fun t => Real.sqrt (b * t / p t))
      (Real.sqrt (b * x / p x) / 2 * (1 / x - pp / p x)) I x := by
  have hz : 0 < b * x / p x := div_pos (mul_pos hb hx) hp
  have hs := Real.sq_sqrt hz.le
  have hs0 := (Real.sqrt_pos.mpr hz).ne'
  convert (((hasDerivWithinAt_id x I).const_mul b).div hjet hp.ne').sqrt hz.ne' using 1
  · rfl
  · simp only [mul_one, id_eq, Pi.div_apply]
    have hs' := (eq_div_iff hp.ne').mp hs
    field_simp
    nlinarith only [congrArg (fun z : ℝ => z * (p x - x * pp)) hs']

theorem radius_prefactor_hasDerivAt {R x : ℝ} (hR : 0 < R) (hx : x < R) :
    HasDerivAt (fun t => Real.sqrt (R / (R - t)))
      (Real.sqrt (R / (R - x)) / (2 * (R - x))) x := by
  have hr : 0 < R - x := sub_pos.mpr hx
  have hz : 0 < R / (R - x) := div_pos hR hr
  have hs := Real.sq_sqrt hz.le
  have hs0 := (Real.sqrt_pos.mpr hz).ne'
  convert ((hasDerivAt_const x R).div ((hasDerivAt_const x R).sub (hasDerivAt_id x)) hr.ne').sqrt hz.ne' using 1
  · rfl
  · simp only [zero_mul, zero_sub, mul_neg, mul_one, neg_neg, Pi.div_apply, id_eq, Pi.sub_apply]
    have hs' := (eq_div_iff hr.ne').mp hs
    field_simp
    nlinarith only [hs']

end GiantVortex.CoreWKB
end
