module

import GiantVortex.Internal.FixedWindowMagneticProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set
namespace GiantVortex

/-- Lemma 4.5: uniform magnetic Cauchy estimates at each fixed inward distance,
with both the radial and outward translated-coordinate formulations. -/
theorem fixed_window_magnetic :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        let b : ℝ := 2 * (n : ℝ) / R ^ 2
        |U.2 (R - L) - (1 - (R - L) ^ 2 / R ^ 2)| ≤
          C * Real.exp (-c * L ^ 2) / (R * (1 + L)) ∧
        |-(deriv U.2 (R - L)) - 2 * (R - L) / R ^ 2| ≤
          C * Real.exp (-c * L ^ 2) / R ∧
        |Γ (-L) - b * L| ≤ C * (L ^ 2 / R + Real.exp (-c * L ^ 2) / (1 + L)) ∧
        |deriv Γ (-L) + b| ≤ C * (L / R + Real.exp (-c * L ^ 2)) :=

by exact GiantVortex.Internal.fixed_window_magnetic_v1

end GiantVortex
end

