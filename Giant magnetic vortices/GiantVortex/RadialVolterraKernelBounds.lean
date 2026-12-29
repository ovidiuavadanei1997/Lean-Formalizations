module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary bounds on the literal radial Volterra kernel in the outer half-core. -/

public section
namespace GiantVortex.RadialCore

theorem outer_half_kernel_le {R u s : ℝ} (hs : 0 < s)
    (hhalf : R / 2 ≤ s) (hsu : s ≤ u) (huR : u ≤ R) :
    (u ^ 2 - s ^ 2) / s ≤ 4 * (R - s) := by
  have hsR : s ≤ R := hsu.trans huR
  have hR0 : 0 ≤ R := hs.le.trans hsR
  have hu0 : 0 ≤ u := hs.le.trans hsu
  have huSq := (sq_le_sq₀ hu0 hR0).mpr huR
  have hfac : 0 ≤ 3 * s - R := by linarith only [hhalf, hs]
  have hprod := mul_nonneg (sub_nonneg.mpr hsR) hfac
  apply (div_le_iff₀ hs).mpr
  nlinarith only [huSq, hprod]

theorem magnetic_value_le_of_scaled_remainder {R s a M : ℝ} (hR : 0 < R)
    (hq : R * (a - (1 - s ^ 2 / R ^ 2)) ≤ M) :
    R * a ≤ 2 * (R - s) + M := by
  have hid : R * a = R * (a - (1 - s ^ 2 / R ^ 2)) + 2 * (R - s) - (R - s) ^ 2 / R := by
    field_simp; ring
  have hpos : 0 ≤ (R - s) ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
  linarith only [hid, hpos, hq]

theorem outer_half_scalar_sq_le {R s φ A c : ℝ} (hs : 0 < s)
    (hhalf : R / 2 ≤ s) (hA : 0 ≤ A)
    (hweighted : s * φ ^ 2 ≤ A * R * Real.exp (-c * (R - s) ^ 2)) :
    φ ^ 2 ≤ 2 * A * Real.exp (-c * (R - s) ^ 2) := by
  have hp := mul_nonneg (show 0 ≤ 2 * s - R by linarith only [hhalf])
    (mul_nonneg hA (Real.exp_pos (-c * (R - s) ^ 2)).le)
  apply (mul_le_mul_iff_right₀ hs).mp
  nlinarith only [hweighted, hp]

theorem outer_half_volterra_integrand_le {R u s a φ A c M : ℝ}
    (hs : 0 < s) (hhalf : R / 2 ≤ s) (hsu : s ≤ u) (huR : u ≤ R)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hq : R * (a - (1 - s ^ 2 / R ^ 2)) ≤ M)
    (hweighted : s * φ ^ 2 ≤ A * R * Real.exp (-c * (R - s) ^ 2)) :
    R * ((u ^ 2 - s ^ 2) / s * a * φ ^ 2) ≤
      16 * A * ((R - s) ^ 2 * Real.exp (-c * (R - s) ^ 2)) +
        8 * A * M * ((R - s) * Real.exp (-c * (R - s) ^ 2)) := by
  have hsR : s ≤ R := hsu.trans huR
  have hR : 0 < R := hs.trans_le hsR
  have ht : 0 ≤ R - s := sub_nonneg.mpr hsR
  have hRa := magnetic_value_le_of_scaled_remainder hR hq
  have hk := outer_half_kernel_le hs hhalf hsu huR
  have hp := outer_half_scalar_sq_le hs hhalf hA hweighted
  have hkp := mul_le_mul hk hRa (mul_nonneg hR.le ha) (by positivity : 0 ≤ 4 * (R - s))
  have hall := mul_le_mul hkp hp (sq_nonneg φ)
    (mul_nonneg (by positivity : 0 ≤ 4 * (R - s)) (by positivity : 0 ≤ 2 * (R - s) + M))
  convert hall using 1 <;> ring

theorem outer_half_derivative_integrand_le {R u s a φ A c M : ℝ}
    (hs : 0 < s) (hhalf : R / 2 ≤ s) (hsu : s ≤ u) (huR : u ≤ R)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hq : R * (a - (1 - s ^ 2 / R ^ 2)) ≤ M)
    (hweighted : s * φ ^ 2 ≤ A * R * Real.exp (-c * (R - s) ^ 2)) :
    R * (2 * u * (a * φ ^ 2 / s)) ≤
      16 * A * ((R - s) * Real.exp (-c * (R - s) ^ 2)) +
        8 * A * M * Real.exp (-c * (R - s) ^ 2) := by
  have hsR : s ≤ R := hsu.trans huR
  have hR : 0 < R := hs.trans_le hsR
  have ht : 0 ≤ R - s := sub_nonneg.mpr hsR
  have hRa := magnetic_value_le_of_scaled_remainder hR hq
  have hk : 2 * u / s ≤ 4 := (div_le_iff₀ hs).mpr (by linarith only [huR, hhalf])
  have hp := outer_half_scalar_sq_le hs hhalf hA hweighted
  have hkp := mul_le_mul hk hRa (mul_nonneg hR.le ha) (by norm_num : (0 : ℝ) ≤ 4)
  have hall := mul_le_mul hkp hp (sq_nonneg φ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by positivity : 0 ≤ 2 * (R - s) + M))
  convert hall using 1 <;> ring

end GiantVortex.RadialCore
end
