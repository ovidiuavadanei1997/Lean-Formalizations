module

import GiantVortex.Internal.RegularOriginRiccatiBoundsProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Uniform logarithmic-slope and Gaussian-ratio bounds for the normalized regular-origin
empty-core solution. The same interval value and first jet satisfy the complete source
equation and origin normalization; every estimate concerns that same constructed pair. -/
theorem regular_origin_riccati_bounds :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
            ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
              let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
              ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                D ⟨K, le_rfl, hKR⟩ = 1 ∧
                (∃ F G : ℝ → ℝ,
                  (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                  (∀ x : Ico K R,
                    HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                    HasDerivWithinAt G
                      ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
                        1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ))) ∧
                (∃ a : ℝ, 0 < a ∧
                  Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                    (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                (∀ x : Ico K R,
                  let π := Real.sqrt (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                    (β : ℝ) - 1 / (4 * (R - x) ^ 2))
                  0 < D x ∧ c * (1 + (x : ℝ)) ≤ -E x / D x ∧
                    |(-E x / D x) - π| ≤ C * π / (1 + (x : ℝ))) ∧
                (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
                  D y / D x ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) :=

by
  exact GiantVortex.Internal.regular_origin_riccati_bounds_v1

end GiantVortex
end

