module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import GiantVortex.CoreWKBErrorNumeric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal square-root ratio and its differentiated factor on a half-radius window. -/

public section
namespace GiantVortex.RadiusSquareRootMultiplier

theorem inverse_sqrt_hasDerivAt {R x : ℝ} (hx : x < R) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (R - t))⁻¹)
      ((Real.sqrt (R - x))⁻¹ / (2 * (R - x))) x :=
  have hu : 0 < R - x := sub_pos.mpr hx
  ((((hasDerivAt_const x R).sub (hasDerivAt_id x)).sqrt hu.ne').inv
    (Real.sqrt_pos.mpr hu).ne').congr_deriv (by
      change -((0 - 1) / (2 * Real.sqrt (R - x))) / Real.sqrt (R - x) ^ 2 = _
      rw [Real.sq_sqrt hu.le]
      field_simp
      norm_num)

theorem sqrt_ratio_bounds {R x s : ℝ} (hR : 0 < R)
    (_hx : 0 ≤ x) (hs : 0 ≤ s) (hxR : 2 * x ≤ R) (hsR : 2 * s ≤ R) :
    0 ≤ Real.sqrt (R - s) / Real.sqrt (R - x) ∧
    Real.sqrt (R - s) / Real.sqrt (R - x) ≤ 2 ∧
    |Real.sqrt (R - s) / Real.sqrt (R - x) - 1| ≤ 2 * |x - s| / R := by
  have hux : 0 < R - x := by linarith only [hR, hxR]
  have hus : 0 < R - s := by linarith only [hR, hsR]
  have hid : Real.sqrt (R - s) / Real.sqrt (R - x) = Real.sqrt ((R - s) / (R - x)) :=
    (Real.sqrt_div' _ hux.le).symm
  have hratio : (R - s) / (R - x) ≤ 4 := (div_le_iff₀ hux).mpr (by linarith only [hxR, hs, hux])
  have hq : Real.sqrt (R - s) / Real.sqrt (R - x) ≤ 2 :=
    hid.trans_le (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [show (2 : ℝ)^2 = 4 from by norm_num] using hratio⟩)
  have hdiff : |Real.sqrt (R - s) / Real.sqrt (R - x) - 1| ≤ |x - s| / (R - x) := by
    have h := CoreWKB.sqrt_sub_one_le (div_nonneg hus.le hux.le)
    rw [← hid, show (R - s) / (R - x) - 1 = (x - s) / (R - x) from by field_simp; ring,
      abs_div, abs_of_pos hux] at h
    exact h
  have hscale : |x - s| / (R - x) ≤ 2 * |x - s| / R :=
    (div_le_div_iff₀ hux hR).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hxR (abs_nonneg (x-s))])
  exact ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hq, hdiff.trans hscale⟩

theorem derivative_factor_bound {R x s : ℝ} (hR : 0 < R)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hxR : 2 * x ≤ R) (hsR : 2 * s ≤ R) :
    |((Real.sqrt (R - x))⁻¹ / (2 * (R - x))) * Real.sqrt (R - s)| ≤ 2 / R :=
  have hux : 0 < R - x := by linarith only [hR, hxR]
  have hq := sqrt_ratio_bounds hR hx hs hxR hsR
  have hid : ((Real.sqrt (R - x))⁻¹ / (2 * (R - x))) * Real.sqrt (R - s) =
      (Real.sqrt (R - s) / Real.sqrt (R - x)) / (2 * (R - x)) := by ring
  have hnonneg : 0 ≤ (Real.sqrt (R - s) / Real.sqrt (R - x)) / (2 * (R - x)) :=
    div_nonneg hq.1 (mul_nonneg (by norm_num) hux.le)
  (congrArg abs hid).trans_le ((abs_of_nonneg hnonneg).trans_le
    ((div_le_div_of_nonneg_right hq.2.1 (by linarith only [hux] : 0 ≤ 2 * (R - x))).trans
      (div_le_div_of_nonneg_left (by norm_num) hR (by linarith only [hxR]))))

end GiantVortex.RadiusSquareRootMultiplier
end
