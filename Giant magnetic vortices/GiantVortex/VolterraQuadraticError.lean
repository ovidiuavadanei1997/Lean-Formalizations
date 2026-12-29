module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Retaining the quantitative inverse-square error in a small Volterra correction. -/

public section
namespace GiantVortex.TerminalWKB

theorem mass_exp_le_of_quadratic_bound {m C η : ℝ}
    (hC : 0 ≤ C) (hm : m ≤ C / (4 * η ^ 2)) (hsmall : C / η ^ 2 ≤ 1 / 4) :
    m * Real.exp m ≤ C / η ^ 2 := by
  have hmquarter : m ≤ 1 / 4 := by
    nlinarith only [hm, hsmall, div_nonneg hC (sq_nonneg η),
      show C / (4 * η ^ 2) = (C / η ^ 2) / 4 by ring]
  have he : Real.exp m ≤ 2 := (Real.exp_le_exp.mpr hmquarter).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  nlinarith only [mul_le_mul hm he (Real.exp_pos m).le
    (div_nonneg hC (mul_nonneg (by norm_num) (sq_nonneg η))),
    div_nonneg hC (sq_nonneg η), show C / (4 * η ^ 2) = (C / η ^ 2) / 4 by ring]

end GiantVortex.TerminalWKB
end
