module

public import GiantVortex.RadialGaussianMoments
public import GiantVortex.RadialVolterraKernelBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on the two literal integrals in the magnetic Volterra formula. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem integral_le_gaussian_moments {f : ℝ → ℝ} (j k : ℕ) {B C c L R u : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c) (hL : 0 < L)
    (hLu : L ≤ R - u) (hu : R / 2 ≤ u)
    (hi : IntervalIntegrable f volume (R / 2) u)
    (hp : ∀ s ∈ Ioo (R / 2) u, f s ≤
      B * ((R - s) ^ j * Real.exp (-c * (R - s) ^ 2)) +
        C * ((R - s) ^ k * Real.exp (-c * (R - s) ^ 2))) :
    (∫ s in (R / 2)..u, f s) ≤
      B * (∫ t in Ici L, t ^ j * Real.exp (-c * t ^ 2)) +
        C * (∫ t in Ici L, t ^ k * Real.exp (-c * t ^ 2)) := by
  have hj : IntervalIntegrable (fun s : ℝ => (R - s) ^ j * Real.exp (-c * (R - s) ^ 2))
      volume (R / 2) u := (by fun_prop : Continuous (fun s : ℝ =>
        (R - s) ^ j * Real.exp (-c * (R - s) ^ 2))).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun s : ℝ => (R - s) ^ k * Real.exp (-c * (R - s) ^ 2))
      volume (R / 2) u := (by fun_prop : Continuous (fun s : ℝ =>
        (R - s) ^ k * Real.exp (-c * (R - s) ^ 2))).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hu hi ((hj.const_mul B).add (hk.const_mul C)) hp
  rw [intervalIntegral.integral_add (hj.const_mul B) (hk.const_mul C),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  exact hm.trans (add_le_add
    (mul_le_mul_of_nonneg_left (shifted_gaussian_moment_interval_le j hc hL hLu hu) hB)
    (mul_le_mul_of_nonneg_left (shifted_gaussian_moment_interval_le k hc hL hLu hu) hC))

theorem deep_volterra_integral_le {F : ℝ → ℝ} {R u D : ℝ}
    (hR : 0 < R) (hu : 0 ≤ u) (huR : u ≤ R)
    (hF : ∀ s ∈ Ioo 0 (R / 2), 0 ≤ F s)
    (hi : IntervalIntegrable F volume 0 (R / 2))
    (hdeep : R ^ 3 * (∫ s in (0 : ℝ)..(R / 2), F s) ≤ D) :
    R * (∫ s in (0 : ℝ)..(R / 2), (u ^ 2 - s ^ 2) * F s) ≤ D := by
  have hw : IntervalIntegrable (fun s : ℝ => (u ^ 2 - s ^ 2) * F s) volume 0 (R / 2) :=
    hi.continuousOn_mul ((continuousOn_const (c := u ^ 2)).sub (continuousOn_id.pow 2))
  have hsq : u ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hu hR.le).mpr huR
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo (half_pos hR).le hw (hi.const_mul (R ^ 2))
    (fun s hs => mul_le_mul_of_nonneg_right
      ((sub_le_self (u ^ 2) (sq_nonneg s)).trans hsq) (hF s hs))
  rw [intervalIntegral.integral_const_mul] at hm
  calc
    R * (∫ s in (0 : ℝ)..(R / 2), (u ^ 2 - s ^ 2) * F s) ≤
        R * (R ^ 2 * ∫ s in (0 : ℝ)..(R / 2), F s) := mul_le_mul_of_nonneg_left hm hR.le
    _ = R ^ 3 * (∫ s in (0 : ℝ)..(R / 2), F s) := by ring
    _ ≤ D := hdeep

theorem scaled_deep_derivative_le {R u I D : ℝ}
    (hR : 2 ≤ R) (huR : u ≤ R) (hI : 0 ≤ I) (hdeep : R ^ 3 * I ≤ D) :
    R * (2 * u * I) ≤ D := by
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 2).trans hR
  have hp := mul_nonneg hR0 (sub_nonneg.mpr hR)
  have h2u : 2 * u ≤ R ^ 2 := by nlinarith only [hp, huR]
  have hcoef : R * (2 * u) ≤ R ^ 3 := by
    convert mul_le_mul_of_nonneg_left h2u hR0 using 1; ring
  calc
    R * (2 * u * I) = (R * (2 * u)) * I := by ring
    _ ≤ R ^ 3 * I := mul_le_mul_of_nonneg_right hcoef hI
    _ ≤ D := hdeep

end GiantVortex.RadialCore
end
