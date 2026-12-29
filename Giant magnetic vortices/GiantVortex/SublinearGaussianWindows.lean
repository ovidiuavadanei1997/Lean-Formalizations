module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic moving-window and power absorption estimates for a Gaussian bound. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem eventually_sublinear_window (α L : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ R : ℝ in atTop,
      2 ≤ R ∧ R ^ α ≤ R / 2 ∧ L ≤ R ^ α ∧ Real.log R ≤ R ^ α := by
  have hsmall := (tendsto_rpow_atTop (sub_pos.mpr hα1)).eventually (eventually_ge_atTop (2 : ℝ))
  have hlarge := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop L)
  have hlog := (isLittleO_log_rpow_atTop hα).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall, hlarge, hlog] with R hR hsmall hlarge hlog
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hp : 0 < R ^ α := Real.rpow_pos_of_pos hR0 α
  have hratio : 2 ≤ R / R ^ α := by
    simpa only [Real.rpow_sub hR0, Real.rpow_one] using hsmall
  have hprod := (le_div_iff₀ hp).mp hratio
  have hhalf : R ^ α ≤ R / 2 := by linarith only [hprod]
  have hlogabs : |Real.log R| ≤ R ^ α := by
    simpa only [Real.norm_eq_abs, one_mul, abs_of_pos hp] using hlog
  exact ⟨hR, hhalf, hlarge, (le_abs_self _).trans hlogabs⟩

theorem gaussian_of_weighted_square {R η φ A c : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hφ : 0 ≤ φ) (hη : η ≤ R / 2)
    (h : (R - η) * φ ^ 2 ≤ A * R * Real.exp (-c * η ^ 2)) :
    φ ≤ Real.sqrt (2 * A) * Real.exp (-(c / 2) * η ^ 2) := by
  have hr : 0 < R - η := by linarith only [hR, hη]
  have hRr : R ≤ 2 * (R - η) := by linarith only [hη]
  have he : 0 ≤ Real.exp (-c * η ^ 2) := (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hRr (mul_nonneg hA he)
  have hprod : φ ^ 2 * (R - η) ≤ (2 * A * Real.exp (-c * η ^ 2)) * (R - η) := by
    nlinarith only [h, hmul]
  have hsq := (mul_le_mul_iff_left₀ hr).mp hprod
  have hsqright : (Real.sqrt (2 * A) * Real.exp (-(c / 2) * η ^ 2)) ^ 2 =
      2 * A * Real.exp (-c * η ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hA), ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hsqright] at hsq
  exact (sq_le_sq₀ hφ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp hsq

theorem gaussian_le_rpow_neg {R t A C c : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : 0 < c)
    (hlog : Real.log R ≤ t) :
    C * Real.exp (-c * t ^ 2) ≤ (C * Real.exp (A ^ 2 / (4 * c))) * R ^ (-A) := by
  have h4c : 0 < 4 * c := mul_pos (by norm_num) hc
  have hs : A * t - c * t ^ 2 ≤ A ^ 2 / (4 * c) := (le_div_iff₀ h4c).mpr (by
    nlinarith only [sq_nonneg (2 * c * t - A)])
  have hlogA := mul_le_mul_of_nonneg_left hlog hA
  rw [Real.rpow_def_of_pos hR, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  nlinarith only [hs, hlogA]

end GiantVortex.RadialCore
end
