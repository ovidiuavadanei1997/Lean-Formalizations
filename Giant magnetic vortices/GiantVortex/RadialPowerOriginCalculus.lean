module

public import GiantVortex.RadialLinearBarrier
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real-power barriers for the regular-singular radial scalar equation. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem power_barrier_hasDerivAt (C ε σ x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun r => C * r ^ σ + ε * r ^ (-σ))
      (C * (σ * x ^ (σ - 1)) + ε * ((-σ) * x ^ (-σ - 1))) x := by
  exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul C).add
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul ε)

theorem power_barrier_deriv_hasDerivAt (C ε σ x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (fun r => C * r ^ σ + ε * r ^ (-σ)))
      (C * (σ * ((σ - 1) * x ^ (σ - 1 - 1))) +
        ε * ((-σ) * ((-σ - 1) * x ^ (-σ - 1 - 1)))) x := by
  have heq : deriv (fun r => C * r ^ σ + ε * r ^ (-σ)) =ᶠ[𝓝 x]
      (fun r => C * (σ * r ^ (σ - 1)) + ε * ((-σ) * r ^ (-σ - 1))) :=
    (show ∀ᶠ r in 𝓝 x, 0 < r from Ioi_mem_nhds hx).mono
      (fun r hr => (power_barrier_hasDerivAt C ε σ r hr).deriv)
  exact ((((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul σ).const_mul C).add
    (((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (-σ)).const_mul ε)).congr_of_eventuallyEq heq

theorem power_barrier_radial_operator (C ε σ x : ℝ) (hx : 0 < x) :
    x ^ 2 * (C * (σ * ((σ - 1) * x ^ (σ - 1 - 1))) +
        ε * ((-σ) * ((-σ - 1) * x ^ (-σ - 1 - 1)))) +
      x * (C * (σ * x ^ (σ - 1)) + ε * ((-σ) * x ^ (-σ - 1))) =
      σ ^ 2 * (C * x ^ σ + ε * x ^ (-σ)) := by
  simp only [Real.rpow_sub hx, Real.rpow_one]
  field_simp [hx.ne']
  ring

end GiantVortex.RadialOrigin
end
