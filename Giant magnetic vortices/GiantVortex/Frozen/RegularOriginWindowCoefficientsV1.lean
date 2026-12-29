module

import GiantVortex.Internal.RegularOriginWindowCoefficientsProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section
open Set
namespace GiantVortex

/-- Joint coefficient and first/second derivative bounds on the actual logarithmic
window of every radial minimizer. All constants precede the individual data. -/
theorem regular_origin_window_coefficients :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
          ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
              ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V →
                radialEnergy n β U ≤ radialEnergy n β V),
                let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let Λ := Clog * Real.sqrt (Real.log R)
                let V₀ : ℝ → ℝ := fun η =>
                  ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 - (β : ℝ) -
                    1 / (4 * (R - η) ^ 2)
                K < Λ ∧ 2 * Λ < R - 1 ∧
                  ∀ η ∈ Icc K (2 * Λ),
                    c * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ C * (1 + η) ^ 2 ∧
                    |deriv V₀ η| ≤ C * (1 + η) ∧ |deriv (deriv V₀) η| ≤ C :=

by
  exact GiantVortex.Internal.regular_origin_window_coefficients_v1

end GiantVortex
end

