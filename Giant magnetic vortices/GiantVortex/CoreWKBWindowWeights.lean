module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary bounds reducing all overlap errors to the fixed cutoff and
the moving cubic-radius error. -/

public section
namespace GiantVortex.CoreWKB

theorem window_inverse_bounds {L x : ℝ} (hL : 1 ≤ L) (hx : L ≤ x) :
    1 / x ^ 2 ≤ 1 / L ^ 2 ∧ 1 / x ^ 4 ≤ 1 / L ^ 2 ∧
      1 / x ^ 3 ≤ 1 / x ∧ 1 / x ^ 4 ≤ 1 := by
  have hL0 : 0 < L := by linarith only [hL]
  have hx0 : 0 < x := hL0.trans_le hx
  have hx1 : 1 ≤ x := hL.trans hx
  have hi : 1 / x ≤ 1 := (div_le_one hx0).2 hx1
  have hi0 : 0 ≤ 1 / x := (one_div_pos.mpr hx0).le
  have h2 : 1 / x ^ 2 ≤ 1 / L ^ 2 := by
    apply one_div_le_one_div_of_le (sq_pos_of_pos hL0)
    exact pow_le_pow_left₀ hL0.le hx 2
  have h42 : (1 / x) ^ 4 ≤ (1 / x) ^ 2 := by
    calc
      _ = (1 / x) ^ 2 * (1 / x) ^ 2 := by ring
      _ ≤ (1 / x) ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hi0 hi) (sq_nonneg _)
      _ = _ := mul_one _
  refine ⟨h2, ?_, ?_, ?_⟩
  · have h42' : 1 / x ^ 4 ≤ 1 / x ^ 2 := by simpa only [one_div_pow] using h42
    exact h42'.trans h2
  · simpa only [one_div_pow] using pow_le_of_le_one hi0 hi (by decide : 3 ≠ 0)
  · simpa only [one_div_pow] using pow_le_one₀ hi0 hi (n := 4)

theorem window_radius_bounds {L M R x : ℝ}
    (hL : 1 ≤ L) (hx : L ≤ x) (hxM : x ≤ M) (hR : 0 < R) :
    x / R ≤ M ^ 3 / R ∧ x ^ 3 / R ≤ M ^ 3 / R ∧
      1 / (R * x) ≤ M ^ 3 / R := by
  have hx1 : 1 ≤ x := hL.trans hx
  have hx0 : 0 < x := by linarith only [hx1]
  have hM1 : 1 ≤ M := hx1.trans hxM
  have hMcube : M ≤ M ^ 3 := by
    nlinarith only [hM1, mul_nonneg (sub_nonneg.mpr hM1) (sq_nonneg M), sq_nonneg (M - 1)]
  refine ⟨div_le_div_of_nonneg_right (hxM.trans hMcube) hR.le,
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0.le hxM 3) hR.le, ?_⟩
  calc
    1 / (R * x) = (1 / x) / R := by ring
    _ ≤ 1 / R := div_le_div_of_nonneg_right ((div_le_one hx0).2 hx1) hR.le
    _ ≤ M ^ 3 / R := div_le_div_of_nonneg_right (hM1.trans hMcube) hR.le

end GiantVortex.CoreWKB
end
