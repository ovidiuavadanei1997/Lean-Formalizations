module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A small Volterra mass puts the normalized correction in a positive cone. -/

public section
namespace GiantVortex.TerminalWKB

theorem mass_exp_le_half {m : ℝ} (hsmall : m ≤ 1 / 4) :
    m * Real.exp m ≤ 1 / 2 := by
  exact calc
    m * Real.exp m ≤ (1 / 4 : ℝ) * Real.exp (1 / 4) :=
      mul_le_mul hsmall (Real.exp_le_exp.mpr hsmall) (Real.exp_pos _).le (by norm_num)
    _ ≤ (1 / 4 : ℝ) * (1 / (1 - 1 / 4)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

theorem value_bounds_of_small_mass {d D m : ℝ} (hD : 0 < D) (hsmall : m ≤ 1 / 4)
    (he : ‖d / D - 1‖ ≤ m * Real.exp m) : D / 2 ≤ d ∧ d ≤ 3 * D / 2 := by
  exact
    let h : |d / D - 1| ≤ 1 / 2 := by
      simpa only [Real.norm_eq_abs] using he.trans (mass_exp_le_half hsmall)
    let hlo : 1 / 2 ≤ d / D := by linarith only [(abs_le.mp h).1]
    let hhi : d / D ≤ 3 / 2 := by linarith only [(abs_le.mp h).2]
    ⟨by linarith only [(le_div_iff₀ hD).mp hlo],
      by linarith only [(div_le_iff₀ hD).mp hhi]⟩

end GiantVortex.TerminalWKB
end
