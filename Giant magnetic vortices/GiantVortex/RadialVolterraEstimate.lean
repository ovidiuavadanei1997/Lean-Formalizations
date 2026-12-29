module

public import GiantVortex.RadialVolterraIntegralBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A-priori estimates for the literal magnetic Volterra integral. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem scaled_volterra_le_of_remainder_bound {a φ : ℝ → ℝ} {R u L A c D M : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hA : 0 ≤ A) (hc : 0 < c) (hM : 0 ≤ M)
    (hu : R / 2 ≤ u) (huL : u ≤ R - L)
    (ha : ∀ s > 0, 0 ≤ a s)
    (hi : IntervalIntegrable (fun s => a s * φ s ^ 2 / s) volume 0 u)
    (hdeep : R ^ 3 * (∫ s in (0 : ℝ)..(R / 2), a s * φ s ^ 2 / s) ≤ D)
    (hq : ∀ s ∈ Icc (R / 2) u, R * (a s - (1 - s ^ 2 / R ^ 2)) ≤ M)
    (hG : ∀ s ∈ Icc (R / 2) u, s * φ s ^ 2 ≤ A * R * Real.exp (-c * (R - s) ^ 2)) :
    R * (∫ s in (0 : ℝ)..u, (u ^ 2 - s ^ 2) / s * a s * φ s ^ 2) ≤
      D + 16 * A * (∫ t in Ici L, t ^ 2 * Real.exp (-c * t ^ 2)) +
        8 * A * M * (∫ t in Ici L, t * Real.exp (-c * t ^ 2)) := by
  have hhalf : 0 < R / 2 := half_pos hR
  have hu0 : 0 < u := hhalf.trans_le hu
  have huR : u ≤ R := huL.trans (sub_le_self _ hL.le)
  have hi0 : IntervalIntegrable (fun s => a s * φ s ^ 2 / s) volume 0 (R / 2) :=
    hi.mono_set (by
      rw [uIcc_of_le hhalf.le, uIcc_of_le hu0.le]
      exact Icc_subset_Icc le_rfl hu)
  have hi1 : IntervalIntegrable (fun s => a s * φ s ^ 2 / s) volume (R / 2) u :=
    hi.mono_set (by
      rw [uIcc_of_le hu, uIcc_of_le hu0.le]
      exact Icc_subset_Icc hhalf.le le_rfl)
  have hw0 : IntervalIntegrable (fun s => (u ^ 2 - s ^ 2) * (a s * φ s ^ 2 / s))
      volume 0 (R / 2) := hi0.continuousOn_mul
    ((continuousOn_const (c := u ^ 2)).sub (continuousOn_id.pow 2))
  have hw1 : IntervalIntegrable (fun s => (u ^ 2 - s ^ 2) * (a s * φ s ^ 2 / s))
      volume (R / 2) u := hi1.continuousOn_mul
    ((continuousOn_const (c := u ^ 2)).sub (continuousOn_id.pow 2))
  have hnear := integral_le_gaussian_moments 2 1 (by positivity : 0 ≤ 16 * A)
    (by positivity : 0 ≤ 8 * A * M) hc hL (by linarith only [huL]) hu (hw1.const_mul R)
    (fun s hs => by
      have hp := outer_half_volterra_integrand_le (hhalf.trans hs.1) hs.1.le hs.2.le huR
        (ha s (hhalf.trans hs.1)) hA hM (hq s ⟨hs.1.le, hs.2.le⟩) (hG s ⟨hs.1.le, hs.2.le⟩)
      convert hp using 1 <;> ring)
  have hd := deep_volterra_integral_le hR hu0.le huR
    (fun s hs => div_nonneg (mul_nonneg (ha s hs.1) (sq_nonneg _)) hs.1.le) hi0 hdeep
  have heq : (∫ s in (0 : ℝ)..u, (u ^ 2 - s ^ 2) / s * a s * φ s ^ 2) =
      ∫ s in (0 : ℝ)..u, (u ^ 2 - s ^ 2) * (a s * φ s ^ 2 / s) := by
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [heq, ← intervalIntegral.integral_add_adjacent_intervals hw0 hw1, mul_add]
  rw [intervalIntegral.integral_const_mul] at hnear
  simpa only [pow_one, add_assoc] using add_le_add hd hnear

theorem scaled_derivative_volterra_le_of_remainder_bound {a φ : ℝ → ℝ} {R u L A c D M : ℝ}
    (hR2 : 2 ≤ R) (hL : 0 < L) (hA : 0 ≤ A) (hc : 0 < c) (hM : 0 ≤ M)
    (hu : R / 2 ≤ u) (huL : u ≤ R - L)
    (ha : ∀ s > 0, 0 ≤ a s)
    (hi : IntervalIntegrable (fun s => a s * φ s ^ 2 / s) volume 0 u)
    (hdeep : R ^ 3 * (∫ s in (0 : ℝ)..(R / 2), a s * φ s ^ 2 / s) ≤ D)
    (hq : ∀ s ∈ Icc (R / 2) u, R * (a s - (1 - s ^ 2 / R ^ 2)) ≤ M)
    (hG : ∀ s ∈ Icc (R / 2) u, s * φ s ^ 2 ≤ A * R * Real.exp (-c * (R - s) ^ 2)) :
    R * (2 * u * ∫ s in (0 : ℝ)..u, a s * φ s ^ 2 / s) ≤
      D + 16 * A * (∫ t in Ici L, t * Real.exp (-c * t ^ 2)) +
        8 * A * M * (∫ t in Ici L, Real.exp (-c * t ^ 2)) := by
  have hR : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le hR2
  have hhalf : 0 < R / 2 := half_pos hR
  have hu0 : 0 < u := hhalf.trans_le hu
  have huR : u ≤ R := huL.trans (sub_le_self _ hL.le)
  have hi0 : IntervalIntegrable (fun s => a s * φ s ^ 2 / s) volume 0 (R / 2) :=
    hi.mono_set (by
      rw [uIcc_of_le hhalf.le, uIcc_of_le hu0.le]
      exact Icc_subset_Icc le_rfl hu)
  have hi1 : IntervalIntegrable (fun s => a s * φ s ^ 2 / s) volume (R / 2) u :=
    hi.mono_set (by
      rw [uIcc_of_le hu, uIcc_of_le hu0.le]
      exact Icc_subset_Icc hhalf.le le_rfl)
  have hnear := integral_le_gaussian_moments 1 0 (by positivity : 0 ≤ 16 * A)
    (by positivity : 0 ≤ 8 * A * M) hc hL (by linarith only [huL]) hu ((hi1.const_mul (2 * u)).const_mul R)
    (fun s hs => by
      simpa only [pow_zero, pow_one, one_mul] using
        outer_half_derivative_integrand_le (hhalf.trans hs.1) hs.1.le hs.2.le huR
          (ha s (hhalf.trans hs.1)) hA hM (hq s ⟨hs.1.le, hs.2.le⟩) (hG s ⟨hs.1.le, hs.2.le⟩))
  have hI0 : 0 ≤ ∫ s in (0 : ℝ)..(R / 2), a s * φ s ^ 2 / s := by
    rw [intervalIntegral.integral_of_le hhalf.le]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun s hs => div_nonneg (mul_nonneg (ha s hs.1) (sq_nonneg _)) hs.1.le))
  have hd := scaled_deep_derivative_le hR2 huR hI0 hdeep
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1, mul_add, mul_add]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnear
  simpa only [pow_zero, pow_one, one_mul, add_assoc] using add_le_add hd hnear

end GiantVortex.RadialCore
end
