module

import GiantVortex.Internal.RegularOriginComparisonProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 10.3: the regular-origin solution, uniform coefficient and Riccati
bounds, and both Weber comparisons with common constants. The normalized
limiting model is selected before the degree and radial minimizer. -/
theorem regular_origin_comparison :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
          ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
                ∃ d e : C(Ici K, ℝ),
                  d ⟨K, le_rfl⟩ = 1 ∧
                  (∀ x : Ici K, 0 < d x) ∧
                  Tendsto d (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                  (∃ f g : ℝ → ℝ,
                    (∀ x : Ici K, f x = d x ∧ g x = e x) ∧
                    (∀ x : Ici K,
                      HasDerivWithinAt f (e x) (Ici K) (x : ℝ) ∧
                      HasDerivWithinAt g (((β : ℝ) * (x : ℝ) ^ 2 - β) * d x)
                        (Ici K) (x : ℝ))) ∧
                  ∀ n : ℕ, ∀ hn : N ≤ n,
                    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                      let Λ := Clog * Real.sqrt (Real.log R)
                      let V₀ : ℝ → ℝ := fun η =>
                        ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 - (β : ℝ) -
                          1 / (4 * (R - η) ^ 2)
                      K < Λ ∧ 2 * Λ < R - 1 ∧
                      ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                        D ⟨K, le_rfl, hKR⟩ = 1 ∧
                        (∃ F G : ℝ → ℝ,
                          (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                          (∀ x : Ico K R,
                            HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                            HasDerivWithinAt G (V₀ x * D x) (Ico K R) (x : ℝ))) ∧
                        (∃ a : ℝ, 0 < a ∧
                          Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                        (∀ x : Ico K R,
                          0 < D x ∧ c * (1 + (x : ℝ)) ≤ -E x / D x ∧
                            |-E x / D x - Real.sqrt (V₀ x)| ≤
                              C * Real.sqrt (V₀ x) / (1 + (x : ℝ))) ∧
                        (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
                          D y / D x ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) ∧
                        (∀ η ∈ Icc K (2 * Λ),
                          c * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ C * (1 + η) ^ 2 ∧
                          |deriv V₀ η| ≤ C * (1 + η) ∧ |deriv (deriv V₀) η| ≤ C ∧
                          |V₀ η - ((β : ℝ) * η ^ 2 - β)| +
                            (1 + η)⁻¹ * |deriv (fun t => V₀ t - ((β : ℝ) * t ^ 2 - β)) η| ≤
                              C * (1 + η) ^ 3 / R) ∧
                        (∀ x : Ico K R, (x : ℝ) ≤ 2 * Λ →
                          |-E x / D x - -e ⟨x, x.property.1⟩ / d ⟨x, x.property.1⟩| ≤
                            C * (1 + (x : ℝ)) ^ 2 / R +
                              C * (1 + 2 * Λ) ^ C * Real.exp (-c * ((2 * Λ) ^ 2 - (x : ℝ) ^ 2))) ∧
                        (∀ x : Ico K R, (x : ℝ) ≤ Λ →
                          |D x - d ⟨x, x.property.1⟩| +
                            (1 + (x : ℝ))⁻¹ * |E x - e ⟨x, x.property.1⟩| ≤
                              C / R * (1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2))) :=

by
  exact GiantVortex.Internal.regular_origin_comparison_v1

end GiantVortex
end

