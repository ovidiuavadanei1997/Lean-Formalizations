module

import GiantVortex.Internal.ExteriorEntryProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section
open Set
namespace GiantVortex

/-- Lemma 8.1: uniform exterior entry in the shifted exponential C² norm,
with the magnetic and scalar rates prescribed by the manuscript. Boundedness
of each supremum's set records the ordinary finite-supremum meaning. -/
theorem exterior_entry
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    (∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      0 < Real.sqrt 2 - ρ ∧ 0 < Real.sqrt (2 * (β : ℝ)) - ρ ∧
        Real.sqrt (2 * (β : ℝ)) - ρ < 2 * (Real.sqrt 2 - ρ)) ∧
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H : ℝ → ℝ := fun y => 1 - U.1 (R + y)
            let S : ℕ → Set ℝ := fun j =>
              (fun y : ℝ =>
                Real.exp ((Real.sqrt 2 - ρ) * (y - K)) * |iteratedDeriv j Γ y| +
                Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * (y - K)) *
                  |iteratedDeriv j H y|) '' Ici K
            (∀ j : ℕ, j ≤ 2 → BddAbove (S j)) ∧
              (∑ j ∈ Finset.range 3, sSup (S j)) ≤ C :=

by exact GiantVortex.Internal.exterior_entry_v1 J hJ hJo ρ hρ hgap

end GiantVortex
end

