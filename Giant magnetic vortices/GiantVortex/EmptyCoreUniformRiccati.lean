module

public import GiantVortex.EmptyCoreRiccatiBound
import Mathlib.Tactic.FieldSimp

/-! Explicit uniform Riccati constants from the same coarse slope lower bound. -/

public section
open Set
namespace GiantVortex.EmptyCore
open RadialFrobenius

theorem ratio_small_of_cutoff {m K : ℝ} (hm : 0 < m) (hK : 4 ≤ K) (hmK : 4 ≤ m * K) :
    (16 / m) / (1 + K) ^ 2 ≤ 1 := by
  have hKpos : 0 < K := by linarith only [hK]
  have hs := mul_le_mul_of_nonneg_right hmK hKpos.le
  have hinc := mul_nonneg hm.le (by nlinarith only [hKpos] : 0 ≤ (1 + K) ^ 2 - K ^ 2)
  rw [div_div, div_le_one (mul_pos hm (sq_pos_of_pos (by linarith only [hKpos] : 0 < 1 + K)))]
  nlinarith only [hs, hinc, hK]

theorem absorption_factor_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : δ / (2 - δ) ≤ δ := by
  apply (div_le_iff₀ (by linarith only [hδ1] : 0 < 2 - δ)).mpr
  have h := mul_nonneg hδ0 (sub_nonneg.mpr hδ1)
  nlinarith only [h]

theorem uniform_radial_log_bounds (n : ℕ) (hn : 1 ≤ n) {β R K m : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 4 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) :
    let B := branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))
    ∀ x ∈ Ico K R,
      let π := Real.sqrt (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - β -
        1 / (4 * (R - x) ^ 2))
      let q := deriv B (R - x) / B (R - x)
      (m / 4) * (1 + x) ≤ q ∧ 0 ≤ q - π ∧ q - π ≤ ((16 / m) / (1 + x) ^ 2) * π := by
  dsimp only
  intro x hx
  have hx4 : 4 ≤ x := hK.trans hx.1
  have hx1 : 1 ≤ x := by linarith only [hx4]
  have hmx : 4 ≤ m * x := hmK.trans (mul_le_mul_of_nonneg_left hx.1 hm.le)
  have hsmall := ratio_small_of_cutoff hm hx4 hmx
  have hb := radial_error_bound_at_left n hn hβ hm hx1 hmx hx.2 hslope
    (lt_of_le_of_lt hsmall (by norm_num : (1 : ℝ) < 2))
  have hV := potential_pos_of_coarse_slope n hβ hm hx1 hmx hslope
    (show R - x ∈ Ioc 0 (R - x) from ⟨sub_pos.mpr hx.2, le_rfl⟩)
  have hl := potential_quadratic_lower n hβ hm hx1 hmx hslope
    (show R - x ∈ Ioc 0 (R - x) from ⟨sub_pos.mpr hx.2, le_rfl⟩)
  rw [sub_sub_cancel] at hl
  have hπlower : (m / 4) * (1 + x) ≤ Real.sqrt
      (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - β - 1 / (4 * (R - x) ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : 0 ≤ m ^ 2 * (1 + x) ^ 2 := mul_nonneg (sq_nonneg m) (sq_nonneg _)
    nlinarith only [hl, hsq]
  refine ⟨?_, hb.1, ?_⟩
  · linarith only [hπlower, hb.1]
  · exact hb.2.trans (mul_le_mul_of_nonneg_right
      (absorption_factor_le (by positivity) hsmall) (Real.sqrt_nonneg _))

end GiantVortex.EmptyCore
end
