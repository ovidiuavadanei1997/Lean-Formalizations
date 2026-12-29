module

public import GiantVortex.RadialTrialRegularity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact magnetic energy of the parabolic trial profile. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialTrial

theorem magnetic_density_eq_indicator_ae (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (fun x => (n : ℝ) ^ 2 / (2 * x) * deriv (magnetic R) x ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc 0 R).indicator (fun x => (2 * (n : ℝ) ^ 2 / R ^ 4) * x) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (volume.ae_ne R)] with x hx hxR
  rcases lt_or_gt_of_ne hxR with hlt | hgt
  · rw [indicator_of_mem (show x ∈ Ioc 0 R from ⟨hx, hlt.le⟩), (magnetic_hasDerivAt_inside hR ⟨hx, hlt⟩).deriv]
    field_simp [ne_of_gt hx, hR.ne']
  · rw [indicator_of_notMem (fun h => (not_le_of_gt hgt) h.2), magnetic_deriv_outside hR hgt]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem magnetic_density_integrable (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x => (n : ℝ) ^ 2 / (2 * x) * deriv (magnetic R) x ^ 2) (Ioi 0) := by
  have hi : IntegrableOn (fun x : ℝ => (2 * (n : ℝ) ^ 2 / R ^ 4) * x) (Ioc 0 R) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact (hi.integrable_indicator measurableSet_Ioc).integrableOn.congr
    (magnetic_density_eq_indicator_ae n hR).symm

theorem magnetic_energy_eq (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ x in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * x) * deriv (magnetic R) x ^ 2) =
      (n : ℝ) ^ 2 / R ^ 2 := by
  rw [integral_congr_ae (magnetic_density_eq_indicator_ae n hR), integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul, integral_id]
  field_simp [hR.ne']
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]

end GiantVortex.RadialTrial
end
