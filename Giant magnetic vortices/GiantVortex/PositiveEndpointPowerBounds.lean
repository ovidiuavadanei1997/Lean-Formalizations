module

public import GiantVortex.PositiveFiniteEndpointFundamentalTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Power bounds obtained by integrating from a zero right trace. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem power_bound_of_zero_trace_and_deriv_bound {p : ℝ → ℝ} {ρ σ B : ℝ}
    (hp : ContDiffOn ℝ 1 p (Ioi 0)) (hσ : 0 < σ)
    (hzero : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ r ∈ Ioc 0 ρ, |deriv p r| ≤ B * r ^ (σ - 1)) :
    ∀ r ∈ Ioc 0 ρ, |p r| ≤ (B / σ) * r ^ σ := by
  intro u hu
  have hexp : -1 < σ - 1 := by simpa only [zero_sub] using sub_lt_sub_right hσ 1
  have hiB : IntervalIntegrable (fun r : ℝ => B * r ^ (σ - 1)) volume 0 u :=
    (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul B
  have hpc : ContinuousOn (deriv p) (Ioi 0) :=
    hp.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hm : AEStronglyMeasurable (deriv p) (volume.restrict (Ioc 0 u)) :=
    (hpc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hdom : ∀ᵐ r ∂volume.restrict (Ioc 0 u), ‖deriv p r‖ ≤ B * r ^ (σ - 1) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => by
      simpa only [Real.norm_eq_abs] using hbound r ⟨hr.1, hr.2.trans hu.2⟩)
  have hi : IntervalIntegrable (deriv p) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mp hiB).mono' hm hdom)
  have hFTC := integral_zero_to_of_hasDerivAt hu.1
    (fun r hr => (hp.differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hr.1)).hasDerivAt) hi hzero
  have hIB := intervalIntegral.norm_integral_le_of_norm_le hu.1.le
    (f := deriv p) (g := fun r : ℝ => B * r ^ (σ - 1))
    (Filter.Eventually.of_forall (fun r hr => by
      simpa only [Real.norm_eq_abs] using hbound r ⟨hr.1, hr.2.trans hu.2⟩)) hiB
  rw [hFTC, sub_zero, Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hexp), sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero] at hIB
  simpa only [div_mul_eq_mul_div, ← mul_div_assoc] using hIB

end GiantVortex.RadialOrigin
end
