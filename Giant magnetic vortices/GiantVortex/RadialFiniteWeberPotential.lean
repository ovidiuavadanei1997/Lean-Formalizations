module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The genuine first two jets of the radial inverse-square correction. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem potential_hasDerivAt (β R x : ℝ) (hx : R - x ≠ 0) :
    HasDerivAt (fun η : ℝ => β + 1 / (4 * (R - η) ^ 2))
      (1 / (2 * (R - x) ^ 3)) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).div ((((hasDerivAt_id x).const_sub R).pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))).const_add β) using 1
  · rfl
  norm_num only [Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, zero_mul, one_mul, mul_neg, neg_neg, zero_sub]
  field_simp [hx]
  ring

theorem potential_first_hasDerivAt (R x : ℝ) (hx : R - x ≠ 0) :
    HasDerivAt (fun η : ℝ => 1 / (2 * (R - η) ^ 3))
      (3 / (2 * (R - x) ^ 4)) x := by
  convert (hasDerivAt_const x (1 : ℝ)).div ((((hasDerivAt_id x).const_sub R).pow 3).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)) using 1
  · rfl
  norm_num only [Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, zero_mul, one_mul, mul_neg, neg_neg, zero_sub]
  field_simp [hx]

end GiantVortex.RadialFiniteWeber
end
