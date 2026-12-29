module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! An ordinary scalar minimum criterion. This does not assert the dilation
admissibility or energy scale law needed for a source radial minimizer. -/

public section

open Set

namespace GiantVortex.RadialScalingOrdinary

/-- A minimum of the scalar scale law at one balances its two varying terms.
No sign restriction on the coefficients is required. -/
theorem scalar_scale_minimum_balance (M V A : ℝ)
    (hmin : ∀ t : ℝ, 0 < t →
      M + A + V ≤ M / t ^ 2 + A + t ^ 2 * V) : M = V := by
  let f : ℝ → ℝ := fun t => M / t ^ 2 + A + t ^ 2 * V
  have hminOn : IsMinOn f (Ioi 0) 1 := by
    intro t ht
    change f 1 ≤ f t
    simpa only [f, one_pow, div_one, one_mul] using hmin t ht
  have hlocal : IsLocalMin f 1 :=
    hminOn.isLocalMin (Ioi_mem_nhds zero_lt_one)
  have hsquare := (hasDerivAt_id (1 : ℝ)).pow 2
  have hquot :=
    (hasDerivAt_const (1 : ℝ) M).div hsquare (by norm_num)
  have hzero := hlocal.hasDerivAt_eq_zero
    ((hquot.add_const A).add (hsquare.mul_const V))
  norm_num at hzero
  linarith only [hzero]

end GiantVortex.RadialScalingOrdinary

end
