module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The second magnetic jet is controlled using its exact differential equation. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_second_bound_of_equation {R η G H P E γ γ' γ'' φ : ℝ}
    (hR : 1 ≤ R) (hη : 0 ≤ η) (hhalf : η ≤ R / 2)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hγ : |γ| ≤ G * (1 + η)) (hγ' : |γ'| ≤ H) (hφ : φ ^ 2 ≤ P * E)
    (heq : γ'' - (R - η)⁻¹ * γ' - (R - η)⁻¹ ^ 2 * γ = 2 * γ * φ ^ 2) :
    |γ''| ≤ (2 * H + 4 * G + 2 * G * P) *
      (1 / R + η / R ^ 2 + (1 + η) * E) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hu : 0 < R - η := by linarith only [hR0, hhalf]
  have hi : (R - η)⁻¹ ≤ 2 / R := by
    rw [inv_eq_one_div, div_le_div_iff₀ hu hR0]
    linarith only [hhalf]
  have hi2 : (R - η)⁻¹ ^ 2 ≤ 4 / R ^ 2 := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hu.le) hi 2
    simpa only [div_pow, show (2 : ℝ)^2 = 4 by norm_num] using h
  have hterm1 : |(R - η)⁻¹ * γ'| ≤ 2 * H / R := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hu.le)]
    have h := mul_le_mul hi hγ' (abs_nonneg _) (div_nonneg (by norm_num) hR0.le)
    convert h using 1; ring
  have hterm2 : |(R - η)⁻¹ ^ 2 * γ| ≤ 4 * G * ((1 + η) / R ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul hi2 hγ (abs_nonneg _) (div_nonneg (by norm_num) (sq_nonneg _))
    convert h using 1; ring
  have hterm3 : |2 * γ * φ ^ 2| ≤ 2 * G * P * ((1 + η) * E) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg φ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hγ (show (0 : ℝ) ≤ 2 by norm_num)) hφ (sq_nonneg _) (by positivity : 0 ≤ 2 * (G * (1 + η)))
    convert h using 1; ring
  have hsum : |γ''| ≤ 2 * H / R + 4 * G * ((1 + η) / R ^ 2) + 2 * G * P * ((1 + η) * E) := by
    have hid : γ'' = (R - η)⁻¹ * γ' + (R - η)⁻¹ ^ 2 * γ + 2 * γ * φ ^ 2 := by linarith only [heq]
    rw [hid]
    have h1 := abs_add_le ((R - η)⁻¹ * γ' + (R - η)⁻¹ ^ 2 * γ) (2 * γ * φ ^ 2)
    have h2 := abs_add_le ((R - η)⁻¹ * γ') ((R - η)⁻¹ ^ 2 * γ)
    linarith only [h1,h2,hterm1,hterm2,hterm3]
  have hrr : 1 / R ^ 2 ≤ 1 / R := by
    apply div_le_div_of_nonneg_left (by norm_num) hR0
    nlinarith only [hR, mul_nonneg hR0.le (sub_nonneg.mpr hR)]
  have hsplit : (1 + η) / R ^ 2 ≤ 1 / R + η / R ^ 2 := by
    rw [add_div]
    exact add_le_add hrr le_rfl
  have hx : 0 ≤ 1 / R := by positivity
  have hy : 0 ≤ η / R ^ 2 := by positivity
  have hz : 0 ≤ (1 + η) * E := by positivity
  have h1 : 2 * H / R ≤ (2 * H) * (1 / R + η / R ^ 2 + (1 + η) * E) := by
    have h := mul_le_mul_of_nonneg_left (show 1 / R ≤ 1 / R + η / R ^ 2 + (1 + η) * E by linarith only [hy,hz]) (show 0 ≤ 2 * H by positivity)
    simpa only [mul_one_div] using h
  have h2 := mul_le_mul_of_nonneg_left (hsplit.trans (le_add_of_nonneg_right hz)) (show 0 ≤ 4 * G by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show (1 + η) * E ≤ 1 / R + η / R ^ 2 + (1 + η) * E by linarith only [hx,hy]) (show 0 ≤ 2 * G * P by positivity)
  nlinarith only [hsum,h1,h2,h3]

end GiantVortex.RadialCore
end
