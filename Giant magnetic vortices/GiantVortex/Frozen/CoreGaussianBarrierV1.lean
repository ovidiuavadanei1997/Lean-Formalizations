module

import GiantVortex.Internal.CoreGaussianBarrierProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set
namespace GiantVortex

/-- Lemma 4.2: a uniform Gaussian barrier on every sublinear moving window,
with an endpoint coefficient for each positive power chosen independently of α. -/
theorem core_gaussian_barrier :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∃ D : Ioi (0 : ℝ) → ℝ, (∀ A, 0 < D A) ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        (∀ η ∈ Icc L₀ (R ^ (α : ℝ)),
          U.1 (R - η) ≤ C * Real.exp (-c * η ^ 2)) ∧
        (∀ A : Ioi (0 : ℝ),
          U.1 (R - R ^ (α : ℝ)) ≤ D A * R ^ (-(A : ℝ))) :=

by exact GiantVortex.Internal.core_gaussian_barrier_v1

end GiantVortex
end

