module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative consequences of the genuine nonzero normalized coefficient limit. -/

public section
namespace GiantVortex.RecessiveSelection

/-- Uniform closeness to a limit separated from zero gives a lower bound on
the unnormalized coefficient with its actual scaling factor. -/
theorem scaled_coefficient_lower {s a A Alim : ℝ}
    (hs : 0 < s) (hsep : a ≤ |Alim|)
    (hclose : |s⁻¹ * A - Alim| < a / 2) :
    a / 2 * s ≤ |A| := by
  have htriangle : |Alim| ≤ |s⁻¹ * A - Alim| + |s⁻¹ * A| := by
    calc
      |Alim| = |(Alim - s⁻¹ * A) + s⁻¹ * A| := by congr 1; ring
      _ ≤ |Alim - s⁻¹ * A| + |s⁻¹ * A| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm Alim]
  have hlower : a / 2 ≤ |s⁻¹ * A| := by linarith only [htriangle, hsep, hclose]
  rw [abs_mul, abs_inv, abs_of_pos hs] at hlower
  have h := mul_le_mul_of_nonneg_left hlower hs.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_comm s (a / 2)] using h

/-- A two-sided WKB comparison at the left endpoint gives a uniform positive
amplitude in terms of the linear symbol bound there. -/
theorem endpoint_amplitude_lower {p P d : ℝ} (hp : 0 < p) (hpP : p ≤ P)
    (hd : (Real.sqrt p)⁻¹ / 2 ≤ d) :
    1 ≤ 2 * Real.sqrt P * d := by
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hd0 : 0 ≤ d := (half_pos (inv_pos.mpr hs)).le.trans hd
  calc
    (1 : ℝ) = 2 * Real.sqrt p * ((Real.sqrt p)⁻¹ / 2) := by field_simp
    _ ≤ 2 * Real.sqrt p * d := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ 2 * Real.sqrt P * d := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpP) (by norm_num)) hd0

end GiantVortex.RecessiveSelection
end
