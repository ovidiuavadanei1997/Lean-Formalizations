module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Vanishing positive-ray traces from a positive power estimate. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem tendsto_zero_of_positive_power_bound {f : ℝ → ℝ} {ρ A σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ)
    (hbound : ∀ r ∈ Ioc 0 ρ, |f r| ≤ A * r ^ σ) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => A * r ^ σ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.mul_def, Real.zero_rpow hσ.ne', mul_zero] using
      (((continuous_const (y := A)).mul (Real.continuous_rpow_const hσ.le)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioc_mem_nhdsGT hρ] with r hr using
    (by simpa only [Real.norm_eq_abs] using hbound r hr)

end GiantVortex.RadialOrigin
end
