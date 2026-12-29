module

import GiantVortex.Internal.CoreCaccioppoliProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 9.3. Weighted core estimate with one coercivity threshold and Gaussian exponent for all logarithmic windows. -/
theorem core_caccioppoli :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ α : ℝ, 0 < α → α < 1 → ∃ c L₀ : ℝ, 0 < c ∧ 1 ≤ L₀ ∧
      ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let γ := fun u => (n : ℝ) / u * U.2 u
            (∀ u ∈ Ioc 0 (R - L₀),
              (1 + (γ u)^2) / 2 ≤ (γ u)^2 - (β : ℝ) * (1 - (U.1 u)^2)) ∧
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              M < R ∧
              (∫ u in Ioc 0 (R - M), u * ((deriv U.1 u)^2 + (γ u)^2 * (U.1 u)^2 + (U.1 u)^2))
                ≤ C + C * R * Real.exp (-c * M^2) :=

by exact GiantVortex.Internal.core_caccioppoli_v1

end GiantVortex
end

