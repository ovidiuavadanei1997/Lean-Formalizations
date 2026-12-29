module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A common lower cutoff for the finite-frame contraction parameter. -/

public section
namespace GiantVortex.FiniteWeber

theorem inverse_square_small {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (hCL : 4 * C ≤ L) :
    0 ≤ C / L ^ 2 ∧ C / L ^ 2 ≤ 1 / 4 := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hsq : L ≤ L ^ 2 := by nlinarith
  exact ⟨div_nonneg hC (sq_nonneg L), (div_le_iff₀ (sq_pos_of_pos hLp)).mpr (by linarith [hCL.trans hsq])⟩

theorem exists_common_smallness_cutoff (Lbase C : ℝ) (hC : 0 ≤ C) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ Lbase ≤ L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → 0 ≤ C / L ^ 2 ∧ C / L ^ 2 ≤ 1 / 4 := by
  let L₀ := max Lbase (max 1 (4 * C))
  have h1 : 1 ≤ L₀ := (le_max_left (1 : ℝ) (4 * C)).trans (le_max_right Lbase _)
  have h4 : 4 * C ≤ L₀ := (le_max_right (1 : ℝ) (4 * C)).trans (le_max_right Lbase _)
  exact ⟨L₀, zero_lt_one.trans_le h1, le_max_left _ _, fun L hL => inverse_square_small hC (h1.trans hL) (h4.trans hL)⟩

end GiantVortex.FiniteWeber
end
