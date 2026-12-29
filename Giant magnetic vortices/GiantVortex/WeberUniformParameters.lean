module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary uniform bounds for the raw Weber cutoff. -/

public section
namespace GiantVortex

theorem weber_cutoff_le_five {ν : ℝ} (hν : 0 < ν) (hν2 : ν ≤ 2) :
    let a := (ν - 1) / 2
    |a| ≤ 1 ∧ |a * (a - 1)| ≤ 1 ∧
      1 + Real.sqrt (2 * ν) + 2 * Real.sqrt |a * (a - 1)| ≤ 5 := by
  intro a
  have ha : -(1 / 2 : ℝ) ≤ a ∧ a ≤ 1 / 2 := by dsimp [a]; constructor <;> linarith
  have haa : |a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hac : |a * (a - 1)| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (a - 1 / 2), mul_nonneg (by linarith : 0 ≤ a + 1 / 2) (by linarith : 0 ≤ 1 / 2 - a)]
  have hs : Real.sqrt (2 * ν) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> linarith
  have ht : Real.sqrt |a * (a - 1)| ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · simpa using hac
  exact ⟨haa, hac, by linarith⟩

end GiantVortex
end
