module

public import GiantVortex.PositiveEndpointPowerBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Derivative powers from the actual regular-singular scalar flux. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem deriv_bound_of_power_flux {f : ℝ → ℝ} {ρ σ B : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hσ : 0 < σ)
    (hzero : Tendsto (fun r => r * deriv f r) (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ r ∈ Ioc 0 ρ,
      |deriv (fun s => s * deriv f s) r| ≤ B * r ^ (σ - 1)) :
    ∀ r ∈ Ioc 0 ρ, |deriv f r| ≤ (B / σ) * r ^ (σ - 1) := by
  have hp : ContDiffOn ℝ 1 (fun r => r * deriv f r) (Ioi 0) :=
    contDiffOn_id.mul (hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num))
  have hb := power_bound_of_zero_trace_and_deriv_bound hp hσ hzero hbound
  intro u hu
  rw [Real.rpow_sub hu.1, Real.rpow_one, ← mul_div_assoc]
  exact (le_div_iff₀ hu.1).mpr
    (by simpa only [abs_mul, abs_of_pos hu.1, mul_comm u] using hb u hu)

end GiantVortex.RadialOrigin
end
