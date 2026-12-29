module

public import GiantVortex.CoreWKBErrorNumeric
public import GiantVortex.RadialTrueOverlapNumeric
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative bounds for the explicitly differentiated WKB prefactors. -/

public section
namespace GiantVortex.CoreWKB

theorem symbol_prefactor_value {b x p : ℝ} (hb : 0 < b) (hx : 0 < x) (hp : 0 < p) :
    |Real.sqrt (b * x / p) - 1| ≤ |p - b * x| / p := by
  have he : b * x / p - 1 = (b * x - p) / p := by field_simp
  calc
    _ ≤ |b * x / p - 1| := sqrt_sub_one_le (div_pos (mul_pos hb hx) hp).le
    _ = |p - b * x| / p := by rw [he, abs_div, abs_of_pos hp, abs_sub_comm]

theorem symbol_prefactor_derivative {K x p pp F : ℝ}
    (hK : 0 ≤ K) (hx : 0 < x) (hp : 0 < p) (hscale : x ≤ K * p)
    (hpp : |pp| ≤ K) (hF : |F| ≤ 3) :
    |F / 2 * (1 / x - pp / p)| / p ≤ (3 / 2 : ℝ) * (K + K ^ 3) / x ^ 2 := by
  have hi := RadialTrueOverlap.inverse_scaled hx hp hscale
  have hn : |1 / x - pp / p| ≤ 1 / x + K / p := by
    calc
      _ ≤ |1 / x| + |pp / p| := abs_sub _ _
      _ = 1 / x + |pp| / p := by rw [abs_of_pos (one_div_pos.mpr hx), abs_div, abs_of_pos hp]
      _ ≤ 1 / x + K / p := add_le_add le_rfl (div_le_div_of_nonneg_right hpp hp.le)
  calc
    _ = (|F| / 2 * |1 / x - pp / p|) / p := by rw [abs_mul, abs_div]; norm_num
    _ ≤ (3 / 2 : ℝ) * (1 / x + K / p) / p := by gcongr
    _ = (3 / 2 : ℝ) * ((1 / x) * (1 / p) + K * (1 / p) ^ 2) := by ring
    _ ≤ (3 / 2 : ℝ) * ((1 / x) * (K * (1 / x)) + K * (K * (1 / x)) ^ 2) := by
      gcongr
    _ = (3 / 2 : ℝ) * (K + K ^ 3) / x ^ 2 := by ring

theorem radius_prefactor_bounds {R x p K : ℝ}
    (hx : 0 < x) (hR : 2 * x ≤ R) (hp : 0 < p)
    (hscale : x ≤ K * p) :
    |Real.sqrt (R / (R - x))| ≤ 3 ∧
    |Real.sqrt (R / (R - x)) - 1| ≤ 2 * x / R ∧
    |Real.sqrt (R / (R - x)) / (2 * (R - x))| / p ≤ 3 * K / (R * x) := by
  have hR0 : 0 < R := by linarith only [hx, hR]
  have hr : 0 < R - x := by linarith only [hx, hR]
  have he : R / (R - x) - 1 = x / (R - x) := by field_simp; ring
  have hratio : x / (R - x) ≤ 2 * x / R := by
    apply (div_le_div_iff₀ hr hR0).2
    nlinarith only [mul_le_mul_of_nonneg_left hR hx.le]
  have hv : |Real.sqrt (R / (R - x)) - 1| ≤ 2 * x / R := by
    calc
      _ ≤ |R / (R - x) - 1| := sqrt_sub_one_le (div_pos hR0 hr).le
      _ = x / (R - x) := by rw [he, abs_of_pos (div_pos hx hr)]
      _ ≤ _ := hratio
  have hF : |Real.sqrt (R / (R - x))| ≤ 3 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsmall : 2 * x / R ≤ 1 := (div_le_one hR0).2 hR
    linarith only [le_abs_self (Real.sqrt (R / (R - x)) - 1), hv, hsmall]
  refine ⟨hF, hv, ?_⟩
  have hinv : 1 / (R - x) ≤ 2 / R := by
    apply (div_le_div_iff₀ hr hR0).2
    linarith only [hR]
  have hi := RadialTrueOverlap.inverse_scaled hx hp hscale
  calc
    _ = |Real.sqrt (R / (R - x))| / 2 * (1 / (R - x)) * (1 / p) := by
      rw [abs_div, abs_of_pos (mul_pos (by norm_num) hr)]
      field_simp
    _ ≤ (3 / 2 : ℝ) * (2 / R) * (K * (1 / x)) := by gcongr
    _ = 3 * K / (R * x) := by ring

end GiantVortex.CoreWKB
end
