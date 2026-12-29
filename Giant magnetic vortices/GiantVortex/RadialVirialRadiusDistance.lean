module

public import GiantVortex.RadialLeadingRadius
public import GiantVortex.ScalarDerivativeLowerDistance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity

/-! The manuscript's quantitative mean-value step for the reduced virial. -/

public section
open Set
namespace GiantVortex.RadialLocalization

theorem radius_distance_of_virial_residual {n β R E : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hR : 0 < R)
    (hres : |-(n ^ 2 / R ^ 2) + β * R ^ 2 / 4| ≤ E * R) :
    |R - Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt n| ≤ 4 * E / β := by
  let R₀ : ℝ := Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt n
  have hR₀ : 0 < R₀ := reference_radius_pos hβ hn
  have hsq : R₀ ^ 2 = 2 * n / Real.sqrt β := reference_radius_sq hβ hn.le
  let G : ℝ → ℝ := fun t => -2 * n ^ 2 / t ^ 3 + β * t / 2
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (6 * n ^ 2 / t ^ 4 + β / 2) t := by
    intro t ht
    have hh := ((hasDerivAt_const t (-2 * n ^ 2)).div ((hasDerivAt_id t).pow 3)
      (pow_ne_zero 3 (ne_of_gt ht))).add (((hasDerivAt_id t).const_mul β).div_const 2)
    simp only [id_eq] at hh
    convert hh using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq]
      norm_num
      field_simp
      ring
  have hG0 : G R₀ = 0 := by
    have hsβ : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ.le
    have hquart : β * R₀ ^ 4 = 4 * n ^ 2 := by
      calc
        β * R₀ ^ 4 = (Real.sqrt β) ^ 2 * (R₀ ^ 2) ^ 2 := by rw [hsβ]; ring
        _ = 4 * n ^ 2 := by rw [hsq]; field_simp; ring
    dsimp only [G]
    field_simp
    nlinarith only [hquart]
  have hGcont : ContinuousOn G (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hGdiff : DifferentiableOn ℝ G (Ioi 0) := fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hGderiv : ∀ t ∈ Ioi (0 : ℝ), β / 2 ≤ deriv G t := by
    intro t ht
    rw [(hd t ht).deriv]
    exact le_add_of_nonneg_left (by positivity)
  have hdist := distance_le_of_derivative_lower (div_pos hβ (by norm_num)) hR hR₀
    hGcont hGdiff hGderiv hG0
  have hGR : |G R| ≤ 2 * E := by
    have hid : G R = 2 / R * (-(n ^ 2 / R ^ 2) + β * R ^ 2 / 4) := by
      dsimp only [G]
      field_simp
      ring
    rw [hid, abs_mul, abs_of_pos (div_pos (by norm_num) hR)]
    have hh := mul_le_mul_of_nonneg_left hres (show 0 ≤ (2 : ℝ) / R by positivity)
    convert hh using 1
    field_simp
  change |R - R₀| ≤ 4 * E / β
  calc
    |R - R₀| ≤ |G R| / (β / 2) := hdist
    _ ≤ (2 * E) / (β / 2) := div_le_div_of_nonneg_right hGR (by positivity)
    _ = 4 * E / β := by ring

end GiantVortex.RadialLocalization
end
