module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Direct differentiation of the literal empty-core coefficient. -/

public section
namespace GiantVortex.EmptyCore

theorem gauge_hasDerivAt (N R x : ℝ) (hu : R - x ≠ 0) :
    HasDerivAt (fun t => N / (R - t) - N * (R - t) / R ^ 2)
      (N / (R - x) ^ 2 + N / R ^ 2) x := by
  have h := (hasDerivAt_id x).const_sub R
  have hd := ((hasDerivAt_const x N).div h hu).sub ((h.const_mul N).div_const (R ^ 2))
  simp only [Pi.div_def, Pi.sub_def, id_eq] at hd
  convert hd using 1
  ring

theorem potential_hasDerivAt (N R β x : ℝ) (hu : R - x ≠ 0) :
    HasDerivAt (fun t => (N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - t) ^ 2))
      (2 * (N / (R - x) - N * (R - x) / R ^ 2) *
        (N / (R - x) ^ 2 + N / R ^ 2) - 1 / (2 * (R - x) ^ 3)) x := by
  have h := (hasDerivAt_id x).const_sub R
  have hq := ((gauge_hasDerivAt N R x hu).pow 2).sub_const β
  have hc := (hasDerivAt_const x (1 : ℝ)).div ((h.pow 2).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu))
  have hd := hq.sub hc
  simp only [Pi.div_def, Pi.sub_def, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  convert hd using 1
  field_simp [hu]
  ring

end GiantVortex.EmptyCore
end
