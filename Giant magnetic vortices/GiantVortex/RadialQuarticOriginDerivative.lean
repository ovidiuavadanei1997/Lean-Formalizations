module

public import GiantVortex.RadialQuadraticOriginBounds
public import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith

/-! A quartic right-origin remainder has a genuine zero right derivative. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem hasDerivWithinAt_zero_of_quartic_remainder {q : ℝ → ℝ}
    (hq0 : q 0 = 0)
    (hO : q =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 4)) :
    HasDerivWithinAt q 0 (Ici 0) 0 := by
  obtain ⟨C, hC, hbound⟩ := hO.exists_pos
  obtain ⟨ρ, hρ, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hbound.bound
  apply hasDerivWithinAt_zero_of_quadratic_bound hq0 (lt_min hρ zero_lt_one) (C := C)
  intro x hx
  have hxρ : x ≤ ρ := hx.2.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := hx.2.trans (min_le_right _ _)
  have hb := hnear ⟨hx.1, hxρ⟩
  change ‖q x‖ ≤ C * ‖x ^ 4‖ at hb
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hx.1] at hb
  have hxSq : x ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hx.1.le zero_le_one).mpr hx1
  have hxFourth : x ^ 4 ≤ x ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxSq)]
  exact hb.trans (mul_le_mul_of_nonneg_left hxFourth hC.le)

end GiantVortex.RadialOrigin
end
