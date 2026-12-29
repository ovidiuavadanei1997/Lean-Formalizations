module

public import GiantVortex.RadialTrialProfiles
public import GiantVortex.PositiveRayContinuousLp
import Mathlib.Tactic.Linarith

/-! Traces and local H¹ data of the literal cutoff trial pair. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialTrial

theorem trial_traces {R : ℝ} (hR : 0 < R) :
    Tendsto (scalar R) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (magnetic R) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (scalar R) atTop (𝓝 1) ∧ Tendsto (magnetic R) atTop (𝓝 0) := by
  refine ⟨((scalar_contDiff R).continuous.tendsto' 0 0 (scalar_eq_zero hR.le)).mono_left
    nhdsWithin_le_nhds, ?_, ?_, ?_⟩
  · exact ((magnetic_continuous R).tendsto' 0 1 (by simp [magnetic])).mono_left nhdsWithin_le_nhds
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (R + 1)] with x hx
    exact (scalar_eq_one hx).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop R] with x hx
    exact (magnetic_eq_zero hR hx).symm

theorem magnetic_deriv_bound_ae_positive {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x : ℝ, 0 < x → |deriv (magnetic R) x| ≤ |-2 * x / R ^ 2| := by
  filter_upwards [volume.ae_ne R] with x hx hx0
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [(magnetic_hasDerivAt_inside hR ⟨hx0, hlt⟩).deriv]
  · rw [magnetic_deriv_outside hR hgt, abs_zero]
    exact abs_nonneg _

theorem trial_local_h1 {R A B : ℝ} (hR : 0 < R) (hA : 0 < A) (hAB : A ≤ B) :
    AbsolutelyContinuousOnInterval (scalar R) A B ∧
    AbsolutelyContinuousOnInterval (magnetic R) A B ∧
    MemLp (scalar R) 2 (volume.restrict (Icc A B)) ∧
    MemLp (deriv (scalar R)) 2 (volume.restrict (Icc A B)) ∧
    MemLp (magnetic R) 2 (volume.restrict (Icc A B)) ∧
    MemLp (deriv (magnetic R)) 2 (volume.restrict (Icc A B)) := by
  have hφ := scalar_contDiff R
  have ha := magnetic_ac R A B
  refine ⟨(hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval, ha,
    RadialVariation.memLp_of_continuousOn_Icc 2 hφ.continuous.continuousOn,
    RadialVariation.memLp_of_continuousOn_Icc 2 (hφ.continuous_deriv (by simp)).continuousOn,
    RadialVariation.memLp_of_continuousOn_Icc 2 (magnetic_continuous R).continuousOn, ?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mp ha.intervalIntegrable_deriv
  apply (RadialVariation.memLp_of_continuousOn_Icc 2
    ((continuous_const.mul continuous_id).div_const (R ^ 2)).continuousOn).of_le hi.aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [magnetic_deriv_bound_ae_positive hR] with x hx hxmem
  simpa only [Real.norm_eq_abs, Pi.mul_apply, id_eq] using hx (hA.trans_le hxmem.1)

end GiantVortex.RadialTrial
end
