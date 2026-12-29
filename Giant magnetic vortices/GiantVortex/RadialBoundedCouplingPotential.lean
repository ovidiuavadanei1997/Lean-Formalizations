module

public import GiantVortex.RadialCorePotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative lower bounds for the actual Langer potential from the lower
magnetic parabola and the coarse radius scale. No profile derivatives enter. -/

public section
namespace GiantVortex.RadialCore

theorem core_langer_potential_lower_le {N C R u a β φ B : ℝ}
    (hN : 2 ≤ N) (hC : 0 < C) (hR : 2 ≤ R)
    (hu : 0 < u) (huR : u ≤ R) (hscale : R ^ 2 ≤ C * N)
    (hfar : C * (B + 4) ≤ R - u) (ha : 1 - u ^ 2 / R ^ 2 ≤ a)
    (hβ : 0 ≤ β) (hβB : β ≤ B) :
    ((R - u) / C) ^ 2 / 4 ≤
      (N * a / u) ^ 2 + β * (φ ^ 2 - 1) - 1 / (4 * u ^ 2) := by
  have hB : 0 ≤ B := hβ.trans hβB
  have hfar4 : 4 * C ≤ R - u := by
    nlinarith only [hfar, mul_nonneg hC.le hB]
  have hD := core_angular_numerator_ge_one hN hC hR hu huR hscale hfar4 ha
  have hDsq : 1 ≤ (N * a) ^ 2 := one_le_pow₀ hD
  have hHardy : 1 / (4 * u ^ 2) ≤ (N * a / u) ^ 2 / 2 := by
    rw [div_pow]
    field_simp
    nlinarith only [hDsq]
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hangle := core_angular_lower hC hR0 hu huR hscale ha
  have hWB : B + 4 ≤ (R - u) / C := (le_div_iff₀ hC).mpr (by
    nlinarith only [hfar])
  have hW4 : 4 ≤ (R - u) / C := by linarith only [hWB, hB]
  have hW0 : 0 ≤ (R - u) / C := le_trans (by norm_num) hW4
  have hG0 : 0 ≤ N * a / u := hW0.trans hangle
  have hsq := (sq_le_sq₀ hW0 hG0).mpr hangle
  have hWsq : 4 * B ≤ ((R - u) / C) ^ 2 := by
    nlinarith only [hWB, sq_nonneg ((R - u) / C - 2)]
  nlinarith only [hHardy, hsq, hβB, mul_nonneg hβ (sq_nonneg φ), hWsq]

end GiantVortex.RadialCore
end
