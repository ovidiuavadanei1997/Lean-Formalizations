module

public import GiantVortex.EndpointGaussianMass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Integrability and a quantitative integral bound from a full radial Gaussian envelope. -/

public section
open Set Filter MeasureTheory
namespace GiantVortex.RadialCore

theorem radial_gaussian_dominated_integral {f : ℝ → ℝ} {a R t A : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hT : 1 ≤ R - t) (hA : 0 ≤ A)
    (hf : ContinuousOn f (Ioc 0 t))
    (hbound : ∀ r ∈ Ioc 0 t,
      |f r| ≤ A * Real.exp (-a * ((R - r) ^ 2 - (R - t) ^ 2))) :
    IntervalIntegrable f volume 0 t ∧ |∫ r in (0 : ℝ)..t, f r| ≤ A / a := by
  have hg : Continuous (fun r : ℝ => A * Real.exp (-a * ((R - r) ^ 2 - (R - t) ^ 2))) := by
    fun_prop
  have hgi := hg.intervalIntegrable (μ := volume) 0 t
  have hi : IntegrableOn f (Ioc 0 t) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hgi).mono'
      (hf.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono (fun r hr => by
        simpa only [Real.norm_eq_abs] using hbound r hr))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi, ?_⟩
  have hb := intervalIntegral.norm_integral_le_of_norm_le (f := f) ht.le
    (Filter.Eventually.of_forall (fun r hr => by
      simpa only [Real.norm_eq_abs] using hbound r hr)) hgi
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hb
  exact hb.trans
    ((mul_le_mul_of_nonneg_left (radial_endpoint_gaussian_mass_le ha ht.le hT) hA).trans_eq (by ring))

end GiantVortex.RadialCore
end
