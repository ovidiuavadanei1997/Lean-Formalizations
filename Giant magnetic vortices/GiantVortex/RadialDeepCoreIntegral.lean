module

public import GiantVortex.RadialCorePointwiseBounds
public import GiantVortex.RadialCoreIntegralBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting the deep-core source at radius one; the singular endpoint is
controlled by the normalized inner estimate, not by dropping the Langer weight. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem deep_core_source_integral_le {a φ : ℝ → ℝ} {A c R : ℝ}
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hR : 2 ≤ R)
    (ha : ∀ u ∈ Ioc 0 (R / 2), a u ≤ 1)
    (hφ : ∀ u ∈ Ioc 0 (R / 2), 0 ≤ φ u)
    (hlinear : ∀ u ∈ Ioc (0 : ℝ) 1, φ u ≤ φ 1 * u)
    (hgauss : ∀ u ∈ Ioc 0 (R / 2),
      u * φ u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2))
    (hi : IntervalIntegrable (fun u => a u * φ u ^ 2 / u) volume 0 (R / 2)) :
    (∫ u in (0 : ℝ)..(R / 2), a u * φ u ^ 2 / u) ≤
      (3 / 2) * A * R * Real.exp (-c * R ^ 2 / 4) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hhalf : 1 ≤ R / 2 := by linarith only [hR]
  have hhalf0 : 0 ≤ R / 2 := (by norm_num : (0 : ℝ) ≤ 1).trans hhalf
  let D : ℝ := A * R * Real.exp (-c * R ^ 2 / 4)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hA hR0.le) (Real.exp_pos _).le
  have hG : ∀ u ∈ Ioc 0 (R / 2), u * φ u ^ 2 ≤ D := by
    intro u hu
    exact (hgauss u hu).trans (mul_le_mul_of_nonneg_left
      (deep_gaussian_exp_le hR0.le hu.2 hc) (mul_nonneg hA hR0.le))
  have hOne : φ 1 ^ 2 ≤ D := by simpa only [one_mul] using hG 1 ⟨zero_lt_one, hhalf⟩
  have hi01 : IntervalIntegrable (fun u => a u * φ u ^ 2 / u) volume 0 1 :=
    hi.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le hhalf0]
      exact Icc_subset_Icc le_rfl hhalf)
  have hi1R : IntervalIntegrable (fun u => a u * φ u ^ 2 / u) volume 1 (R / 2) :=
    hi.mono_set (by
      rw [uIcc_of_le hhalf, uIcc_of_le hhalf0]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hinner : (∫ u in (0 : ℝ)..1, a u * φ u ^ 2 / u) ≤ φ 1 ^ 2 / 2 := by
    have hp : IntervalIntegrable (fun u : ℝ => φ 1 ^ 2 * u) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1) hi01 hp
      (fun u hu => source_le_of_linear_bound hu.1
        (ha u ⟨hu.1, hu.2.le.trans hhalf⟩) (hφ u ⟨hu.1, hu.2.le.trans hhalf⟩)
        (hlinear u ⟨hu.1, hu.2.le⟩))
    rw [intervalIntegral.integral_const_mul, integral_id] at hm
    norm_num at hm
    linarith only [hm]
  have houter : (∫ u in (1 : ℝ)..(R / 2), a u * φ u ^ 2 / u) ≤ D := by
    have hp : IntervalIntegrable (fun u : ℝ => D / u ^ 2) volume 1 (R / 2) :=
      ((continuousOn_const.div (continuousOn_id.pow 2)
        (fun u hu => pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le hu.1)))) :
        ContinuousOn (fun u : ℝ => D / u ^ 2) (Icc 1 (R / 2))).intervalIntegrable_of_Icc hhalf
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hhalf hi1R hp
      (fun u hu => source_le_of_weighted_bound (zero_lt_one.trans hu.1)
        (ha u ⟨zero_lt_one.trans hu.1, hu.2.le⟩) (hG u ⟨zero_lt_one.trans hu.1, hu.2.le⟩))
    have heq : (∫ u in (1 : ℝ)..(R / 2), D / u ^ 2) =
        D * ∫ u in (1 : ℝ)..(R / 2), 1 / u ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      ring
    rw [heq] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (integral_one_div_sq_le_one hhalf) hD).trans_eq (mul_one D))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi1R]
  calc
    (∫ u in (0 : ℝ)..1, a u * φ u ^ 2 / u) +
        (∫ u in (1 : ℝ)..(R / 2), a u * φ u ^ 2 / u) ≤ φ 1 ^ 2 / 2 + D :=
      add_le_add hinner houter
    _ ≤ (3 / 2) * D := by linarith only [hOne]
    _ = (3 / 2) * A * R * Real.exp (-c * R ^ 2 / 4) := by dsimp [D]; ring

end GiantVortex.RadialCore
end
