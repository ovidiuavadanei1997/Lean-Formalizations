module

public import GiantVortex.LangerOriginJets
public import GiantVortex.RadialFrobeniusFirstJetLimit
public import GiantVortex.PositiveFiniteEndpointFundamentalTheorem
import Mathlib.Tactic.Ring

/-! The radial orientation of the physical scalar Wronskian and its origin trace. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem langer_branch_wronskian_tendsto_zero {f : ℝ → ℝ} {A B : ℝ}
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (deriv f x) x)
    (hvalue : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ A * x)
    (hjet : ∀ x ∈ Ioc (0 : ℝ) 1, |deriv f x| ≤ B)
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 0))
    (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    Tendsto (fun r =>
      deriv (fun s => Real.sqrt s * f s) r * RadialFrobenius.branch n a b r -
        (Real.sqrt r * f r) * deriv (RadialFrobenius.branch n a b) r)
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.sqrt_zero, zero_mul, mul_zero, sub_zero] using
    ((langer_deriv_tendsto_zero hf hvalue hjet).mul
      (RadialFrobenius.branch_tendsto_zero n a b)).sub
      ((((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).mul hzero).mul
        (RadialFrobenius.branch_deriv_tendsto_zero n hn a b))

end GiantVortex.RadialCore
end
