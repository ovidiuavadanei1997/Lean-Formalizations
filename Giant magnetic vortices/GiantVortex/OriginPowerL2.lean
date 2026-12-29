module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! Local square integrability from a positive-ray power bound. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialOrigin

theorem memLp_two_Ioc_of_power_bound {f : ℝ → ℝ} {ρ A σ : ℝ}
    (hρ : 0 ≤ ρ) (hσ : -1 < 2 * σ) (hA : 0 ≤ A)
    (hf : ContinuousOn f (Ioi 0))
    (hbound : ∀ r ∈ Ioc 0 ρ, |f r| ≤ A * r ^ σ) :
    MemLp f 2 (volume.restrict (Ioc 0 ρ)) := by
  have hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 ρ)) :=
    (hf.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hi : IntegrableOn (fun r : ℝ => A ^ 2 * r ^ (2 * σ)) (Ioc 0 ρ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).mp
      ((intervalIntegral.intervalIntegrable_rpow' hσ).const_mul (A ^ 2))
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine hi.mono' (hm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hs := (sq_le_sq₀ (abs_nonneg (f r))
    (mul_nonneg hA (Real.rpow_pos_of_pos hr.1 σ).le)).mpr (hbound r hr)
  simpa only [Real.norm_eq_abs, abs_pow, sq_abs, mul_pow,
    mul_comm 2 σ, Real.rpow_mul hr.1.le, Real.rpow_two] using hs

theorem memLp_two_Icc_of_near_origin {f : ℝ → ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hf : ContinuousOn f (Ioi 0))
    (hnear : MemLp f 2 (volume.restrict (Ioc 0 ρ))) :
    MemLp f 2 (volume.restrict (Icc 0 R)) := by
  have hi : IntervalIntegrable (fun r => f r ^ 2) volume 0 ρ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mpr hnear.integrable_sq
  have hfar : IntervalIntegrable (fun r => f r ^ 2) volume ρ R :=
    ((hf.mono (fun r hr => (lt_min hρ hR).trans_le hr.1)).pow 2).intervalIntegrable
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (memLp_two_iff_integrable_sq
    ((hf.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp (hi.trans hfar))

end GiantVortex.RadialOrigin
end
