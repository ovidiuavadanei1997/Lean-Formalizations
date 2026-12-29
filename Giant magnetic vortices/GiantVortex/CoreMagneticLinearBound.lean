module

public import GiantVortex.RadialVolterraKernelBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A linear magnetic coefficient bound from the scaled Volterra remainder. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_linear_bound_of_scaled_remainder {n R s a Q K : ℝ}
    (hn : 0 ≤ n) (hR : 0 < R) (hs : 0 < s) (hhalf : R ≤ 2 * s) (hsR : s ≤ R)
    (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hscale : n ≤ K * R ^ 2)
    (hq : R * (a - (1 - s ^ 2 / R ^ 2)) ≤ Q) :
    |n / s * a| ≤ (2 * K * (2 + Q)) * (1 + (R - s)) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hn.trans hscale) (sq_pos_of_pos hR)
  have hk : n / R ^ 2 ≤ K := (div_le_iff₀ (sq_pos_of_pos hR)).mpr hscale
  have ht : R / s ≤ 2 := (div_le_iff₀ hs).mpr (by linarith only [hhalf])
  have hRa := magnetic_value_le_of_scaled_remainder hR hq
  have hη : 0 ≤ R - s := sub_nonneg.mpr hsR
  have hkt : (n / R ^ 2) * (R / s) ≤ 2 * K := by
    have h := mul_le_mul hk ht (div_nonneg hR.le hs.le) hK
    linarith only [h]
  have hb := mul_le_mul hkt hRa (mul_nonneg hR.le ha) (by positivity : 0 ≤ 2 * K)
  have hid : n / s * a = (n / R ^ 2) * (R / s) * (R * a) := by field_simp
  have hQη := mul_nonneg hQ hη
  have hlast : 2 * (R - s) + Q ≤ (2 + Q) * (1 + (R - s)) := by nlinarith only [hQη]
  rw [abs_of_nonneg (mul_nonneg (div_nonneg hn hs.le) ha), hid]
  exact hb.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlast (show 0 ≤ 2 * K by positivity))

end GiantVortex.RadialCore
end
