module

public import GiantVortex.PrivateGaussianMomentsBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Literal Gaussian moments and a cutoff chosen after fixing the Gaussian constants. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem gaussian_moment_integrableOn (j : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-c * t ^ 2)) (Ici L) := by
  have h := PrivateGaussianMoments.density_integrableOn (j : ℝ) hc hL
  change IntegrableOn (fun t : ℝ => t ^ (j : ℝ) * Real.exp (-c * t ^ 2)) (Ici L) at h
  simpa only [Real.rpow_natCast] using h

theorem gaussian_moment_nonneg (j : ℕ) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ ∫ t in Ici L, t ^ j * Real.exp (-c * t ^ 2) := by
  exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ici).mono
    (fun t ht => mul_nonneg (pow_nonneg (hL.trans ht) j) (Real.exp_pos _).le))

theorem gaussian_moment_interval_le (j : ℕ) {c L a b : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hLa : L ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, t ^ j * Real.exp (-c * t ^ 2)) ≤
      ∫ t in Ici L, t ^ j * Real.exp (-c * t ^ 2) := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set (gaussian_moment_integrableOn j hc hL)
    ((ae_restrict_mem measurableSet_Ici).mono
      (fun t ht => mul_nonneg (pow_nonneg (hL.le.trans ht) j) (Real.exp_pos _).le))
    (show Ioc a b ⊆ Ici L from fun t ht => hLa.trans ht.1.le).eventuallySubset

theorem exists_volterra_gaussian_cutoff (A L0 : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ L > 0, L0 ≤ L ∧
      8 * A * (∫ t in Ici L, t * Real.exp (-c * t ^ 2)) ≤ 1 / 2 := by
  have hlim : Tendsto (fun L : ℝ => 8 * A * ∫ t in Ici L, t * Real.exp (-c * t ^ 2))
      atTop (𝓝 0) := by
    simpa only [PrivateGaussianMoments.zeroth, PrivateGaussianMoments.density, Real.rpow_one,
      mul_zero] using (PrivateGaussianMoments.zeroth_tendsto_zero 1 hc).const_mul (8 * A)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max 1 (max L0 K), zero_lt_one.trans_le (le_max_left _ _),
    (le_max_left L0 K).trans (le_max_right _ _), ?_⟩
  exact (hK _ ((le_max_right L0 K).trans (le_max_right _ _))).le

theorem shifted_gaussian_moment_interval_le (j : ℕ) {c L R u : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hLu : L ≤ R - u) (hu : R / 2 ≤ u) :
    (∫ s in (R / 2)..u, (R - s) ^ j * Real.exp (-c * (R - s) ^ 2)) ≤
      ∫ t in Ici L, t ^ j * Real.exp (-c * t ^ 2) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ j * Real.exp (-c * t ^ 2)) R]
  exact gaussian_moment_interval_le j hc hL hLu (by linarith only [hu])

end GiantVortex.RadialCore
end
