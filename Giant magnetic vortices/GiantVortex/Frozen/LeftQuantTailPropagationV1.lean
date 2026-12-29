module

import GiantVortex.Internal.LeftQuantTailPropagationProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set
namespace GiantVortex

/-- Lemma 11.1. Gaussian scalar and corrected gauge estimates, and the absolute gauge estimate on every logarithmic window. -/
theorem left_quant_tail_propagation :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ A K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun η => U.1 (R - η)
            let Γ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
            let f := fun η => (interfaceOrbit β).1 (-η)
            let g := fun η => (interfaceOrbit β).2 (-η)
            let P := fun η => (n : ℝ) / (R - η) - n * (R - η) / R^2 - Real.sqrt β * η
            ∀ η ∈ Icc K (A * Real.sqrt (Real.log R)),
              η < R ∧
              |Φ η - f η| + (1 + η)⁻¹ * |deriv Φ η - deriv f η|
                ≤ C / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
              |Γ η - g η - P η| + (1 + η)⁻¹ * |deriv Γ η - deriv g η - deriv P η|
                ≤ C / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
              |Γ η - g η| + (1 + η)⁻¹ * |deriv Γ η - deriv g η|
                ≤ C / R * (1 + η)^2 :=

by exact GiantVortex.Internal.left_quant_tail_propagation_v1

end GiantVortex
end

