module

import GiantVortex.Internal.TrueOverlapEstimatesProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set MeasureTheory
namespace GiantVortex

/-- Lemma 5.1: joint sharp expansions of the positive radial overlap symbol
and its first two derivatives, with the uniform three-term weighted integral. -/
theorem true_overlap_estimates :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let I := Icc L T
          let b : ℝ := 2 * (n : ℝ) / R ^ 2
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let p : ℝ → ℝ := fun η =>
            Real.sqrt ((Γ η) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
          (∀ η ∈ I,
            |p η - (b * η - (β : ℝ) / (2 * b * η))| ≤
              C * (1 / η ^ 3 + η ^ 2 / R) ∧
            |derivWithin p I η - (b + (β : ℝ) / (2 * b * η ^ 2))| ≤
              C * (1 / η ^ 4 + η / R) ∧
            |derivWithin (derivWithin p I) I η + (β : ℝ) / (b * η ^ 3)| ≤
              C * (1 / η ^ 5 + 1 / R)) ∧
          (∫ η in L..T,
            |derivWithin (derivWithin p I) I η| / (p η) ^ 2 +
              |derivWithin p I η| ^ 2 / (p η) ^ 3 +
              (β : ℝ) * (Φ η) ^ 2 / p η) ≤ C / L ^ 2 :=

by
  exact GiantVortex.Internal.true_overlap_estimates_v1

end GiantVortex
end

