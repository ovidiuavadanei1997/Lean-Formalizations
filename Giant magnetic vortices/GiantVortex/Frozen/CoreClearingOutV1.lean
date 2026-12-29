module

import GiantVortex.Internal.CoreClearingOutProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set
namespace GiantVortex

/-- Lemma 4.3: joint scalar clearing-out, sharp magnetic remainder and
translated magnetic jets on every fixed sublinear core window. -/
theorem core_clearing_out :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
        let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        let b : ℝ := 2 * (n : ℝ) / R ^ 2
        ∀ η ∈ Icc L₀ (R ^ (α : ℝ)),
          Φ η + |deriv Φ η| / (1 + η) ≤ C * Real.exp (-c * η ^ 2) ∧
          0 ≤ q (R - η) ∧
          q (R - η) ≤ C * Real.exp (-c * η ^ 2) / (R * (1 + η)) ∧
          |deriv q (R - η)| ≤ C * Real.exp (-c * η ^ 2) / R ∧
          |Γ η - b * η| ≤ C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η)) ∧
          |deriv Γ η - b| ≤ C * (η / R + Real.exp (-c * η ^ 2)) ∧
          |deriv (deriv Γ) η| ≤
            C * (1 / R + η / R ^ 2 + (1 + η) * Real.exp (-c * η ^ 2)) :=

by exact GiantVortex.Internal.core_clearing_out_v1

end GiantVortex
end

