module

public import GiantVortex.PrivateGaussianMomentsBasic
public import GiantVortex.LeftlineModelRowsV1
import Mathlib.Tactic.Ring

/-! Actual L1 and exact small mass for the cubic Gaussian envelope used by
the damped magnetic position Green row. The coefficient is nonnegative and
one cutoff is chosen before every eventual parameter and output point. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.DampedMagneticGreen

/-- The cubic Gaussian is an actual nonnegative L1 majorant, with exact
mass given by the canonical third-power Gaussian tail. -/
theorem cubic_gaussian_integrable_and_mass {X B d : ℝ}
    (hX : 0 < X) (hB : 0 ≤ B) (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => B * (X + t) ^ 3 * exp (-d * (X + t) ^ 2)) (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ B * (X + t) ^ 3 * exp (-d * (X + t) ^ 2)) ∧
      (∫ t : ℝ in Ici 0, B * (X + t) ^ 3 * exp (-d * (X + t) ^ 2)) =
        B * PrivateGaussianMoments.zeroth 3 d X := by
  have hfun : (fun s : ℝ => B * s ^ 3 * exp (-d * s ^ 2)) =
      (fun s : ℝ => B * PrivateGaussianMoments.density 3 d s) := by
    funext s
    dsimp only [PrivateGaussianMoments.density]
    rw [rpow_ofNat]
    ring
  have hf : IntegrableOn (fun s : ℝ => B * s ^ 3 * exp (-d * s ^ 2)) (Ici X) := by
    rw [hfun]
    exact (PrivateGaussianMoments.density_integrableOn (3 : ℝ) hd hX).const_mul B
  have hi := LeftlineModelRowsV1.integrableOn_Ici_add_left X 0
    (by simpa only [add_zero] using hf)
  refine ⟨hi, ?_, ?_⟩
  · intro t ht
    exact mul_nonneg (mul_nonneg hB (pow_nonneg (add_pos_of_pos_of_nonneg hX ht).le 3))
      (exp_pos _).le
  · change (∫ t : ℝ in Ici 0, B * (X + t) ^ 3 * exp (-d * (X + t) ^ 2)) =
      B * ∫ s : ℝ in Ici X, PrivateGaussianMoments.density 3 d s
    rw [LeftlineModelRowsV1.integral_Ici_add_left
      (fun s : ℝ => B * s ^ 3 * exp (-d * s ^ 2)) X 0, add_zero,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ici
    intro s _
    dsimp only [PrivateGaussianMoments.density]
    rw [rpow_ofNat]
    ring

/-- A single cutoff exceeds an arbitrary floor and makes the actual common
nonnegative cubic-Gaussian mass small before all future rows and parameters. -/
theorem exists_small_cubic_gaussian (B d Xmin ε : ℝ)
    (hB : 0 ≤ B) (hd : 0 < d) (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ Xmin ≤ X ∧
      IntegrableOn (fun t : ℝ => B * (X + t) ^ 3 * exp (-d * (X + t) ^ 2)) (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ B * (X + t) ^ 3 * exp (-d * (X + t) ^ 2)) ∧
      (∫ t : ℝ in Ici 0, B * (X + t) ^ 3 * exp (-d * (X + t) ^ 2)) < ε := by
  have hlim : Tendsto (fun X : ℝ => B * PrivateGaussianMoments.zeroth 3 d X)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (PrivateGaussianMoments.zeroth_tendsto_zero 3 hd).const_mul B
  obtain ⟨X, hsmall, hfloor⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max 1 Xmin))).exists
  have hXone : 1 ≤ X := (le_max_left _ _).trans hfloor
  have hXpos : 0 < X := zero_lt_one.trans_le hXone
  have hactual := cubic_gaussian_integrable_and_mass hXpos hB hd
  refine ⟨X, hXone, (le_max_right _ _).trans hfloor, hactual.1, hactual.2.1, ?_⟩
  rw [hactual.2.2]
  exact hsmall

end GiantVortex.DampedMagneticGreen

end
