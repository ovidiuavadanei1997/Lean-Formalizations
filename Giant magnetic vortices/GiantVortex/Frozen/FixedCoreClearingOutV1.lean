module

import GiantVortex.Internal.FixedCoreClearingOutProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set
namespace GiantVortex

/-- Corollary 4.4: the two sums of closed-core suprema for the source origin
realization, using actual radial right derivatives at the origin. -/
theorem fixed_core_clearing_out :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        U.1 0 = 0 → U.2 0 = 1 →
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        ∀ M ∈ Icc L₀ (R ^ (α : ℝ)),
          sSup (U.1 '' Icc 0 (R - M)) +
              sSup ((fun r => |derivWithin U.1 (Ici 0) r| / (1 + R - r)) '' Icc 0 (R - M)) ≤
            C * Real.exp (-c * M ^ 2) ∧
          sSup ((fun r => |q r|) '' Icc 0 (R - M)) +
              R * sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 (R - M)) ≤
            C * Real.exp (-c * M ^ 2) :=

by
  exact GiantVortex.Internal.fixed_core_clearing_out_v1

end GiantVortex
end

