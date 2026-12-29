module

import GiantVortex.Internal.RegularOriginWellDefinedProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- The empty-core regular-origin scalar solution exists uniquely on the actual closed-left,
open-right tail, with positive Frobenius coefficient and normalization at K. Classical
within-derivative representatives express intrinsic regularity, without prescribing any
off-domain values or a derivative asymptotic for competing solutions. -/
theorem regular_origin_well_defined :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          ∃ hKR : K < R,
            ∃! D : C(Ico K R, ℝ),
              D ⟨K, le_rfl, hKR⟩ = 1 ∧
              (∃ E : C(Ico K R, ℝ), ∃ F G : ℝ → ℝ,
                (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                (∀ x : Ico K R,
                  HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                  HasDerivWithinAt G
                    ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                      (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                    (Ico K R) (x : ℝ))) ∧
              (∃ c : ℝ, 0 < c ∧
                Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 c)) :=

by
  exact GiantVortex.Internal.regular_origin_well_defined_v1

end GiantVortex
end

