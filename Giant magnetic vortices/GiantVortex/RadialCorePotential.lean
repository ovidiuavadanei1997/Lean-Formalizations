module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative lower bounds for the actual Langer potential from the lower
magnetic parabola and the coarse radius scale. No profile derivatives enter. -/

public section
namespace GiantVortex.RadialCore

theorem core_angular_lower {N C R u a : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hu : 0 < u) (huR : u ≤ R) (hscale : R ^ 2 ≤ C * N)
    (ha : 1 - u ^ 2 / R ^ 2 ≤ a) : (R - u) / C ≤ N * a / u := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hu2 : u ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hu.le hR.le).mpr huR
  have ha0 : 0 ≤ a := (sub_nonneg.mpr ((div_le_one hR2).mpr hu2)).trans ha
  have hpara : R ^ 2 - u ^ 2 ≤ R ^ 2 * a := by
    have h := (mul_le_mul_of_nonneg_left ha hR2.le)
    field_simp [hR.ne'] at h
    nlinarith only [h]
  have hupper := mul_le_mul_of_nonneg_right hscale ha0
  have hshape : u * (R - u) ≤ R ^ 2 - u ^ 2 := by nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr huR)]
  apply (div_le_iff₀ hC).mpr
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hu).mpr (by nlinarith only [hshape, hpara, hupper])

theorem core_angular_numerator_ge_one {N C R u a : ℝ}
    (hN : 2 ≤ N) (hC : 0 < C) (hR : 2 ≤ R)
    (hu : 0 < u) (huR : u ≤ R) (hscale : R ^ 2 ≤ C * N)
    (hfar : 4 * C ≤ R - u) (ha : 1 - u ^ 2 / R ^ 2 ≤ a) : 1 ≤ N * a := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hu2 : u ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hu.le hR0.le).mpr huR
  have ha0 : 0 ≤ a := (sub_nonneg.mpr ((div_le_one hR2).mpr hu2)).trans ha
  by_contra h
  have hNa : N * a < 1 := lt_of_not_ge h
  have haHalf : a < 1 / 2 := by nlinarith only [hNa, mul_le_mul_of_nonneg_right hN ha0]
  have hpara : (1 - a) * R ^ 2 ≤ u ^ 2 := (le_div_iff₀ hR2).mp (by linarith only [ha])
  have huSq : 1 ≤ u ^ 2 := by nlinarith only [hpara, mul_lt_mul_of_pos_right haHalf hR2, hR, sq_nonneg (R - 2)]
  have huOne : 1 ≤ u := (one_le_sq_iff₀ hu.le).mp huSq
  have hang := core_angular_lower hC hR0 hu huR hscale ha
  have hfour : 4 ≤ (R - u) / C := (le_div_iff₀ hC).mpr hfar
  have hfouru := (le_div_iff₀ hu).mp (hfour.trans hang)
  linarith only [hfouru, huOne, hNa]

theorem core_langer_potential_lower {N C R u a β φ : ℝ}
    (hN : 2 ≤ N) (hC : 0 < C) (hR : 2 ≤ R)
    (hu : 0 < u) (huR : u ≤ R) (hscale : R ^ 2 ≤ C * N)
    (hfar : 4 * C ≤ R - u) (ha : 1 - u ^ 2 / R ^ 2 ≤ a)
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4) :
    ((R - u) / C) ^ 2 / 4 ≤
      (N * a / u) ^ 2 + β * (φ ^ 2 - 1) - 1 / (4 * u ^ 2) := by
  have hD := core_angular_numerator_ge_one hN hC hR hu huR hscale hfar ha
  have hDsq : 1 ≤ (N * a) ^ 2 := one_le_pow₀ hD
  have hHardy : 1 / (4 * u ^ 2) ≤ (N * a / u) ^ 2 / 2 := by
    rw [div_pow]
    field_simp
    nlinarith only [hDsq]
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hangle := core_angular_lower hC hR0 hu huR hscale ha
  have hW4 : 4 ≤ (R - u) / C := (le_div_iff₀ hC).mpr hfar
  have hW0 : 0 ≤ (R - u) / C := le_trans (by norm_num) hW4
  have hG0 : 0 ≤ N * a / u := hW0.trans hangle
  have hsq := (sq_le_sq₀ hW0 hG0).mpr hangle
  nlinarith only [hHardy, hsq, hβ4, mul_nonneg hβ (sq_nonneg φ), hW4,
    sq_nonneg ((R - u) / C - 4)]

end GiantVortex.RadialCore
end
