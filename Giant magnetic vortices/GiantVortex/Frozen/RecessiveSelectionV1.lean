module

import GiantVortex.Internal.RecessiveSelectionProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set MeasureTheory
namespace GiantVortex

/-- Lemma 5.3: the actual transformed minimizer has an exponentially small
growing coefficient in the source-normalized finite Weber frame. Under the
source's uniform nonzero coefficient limit, its relative contribution is
uniformly small on the smaller overlap. Frames are specified only by their
defining ODE and normalization; no WKB or clearing-out estimate is assumed. -/
theorem recessive_selection :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L → ∃ C_L : ℝ, 0 < C_L ∧
      ∀ α αhat : Ioo (0 : ℝ) 1, (α : ℝ) < (αhat : ℝ) →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
          ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
          ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
            radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let M : J → Ici N → ℝ := fun β n => R β n ^ (α : ℝ)
          let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
          let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
          let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
          let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
            (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
          let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
          let p : J → Ici N → ℝ → ℝ := fun β n η =>
            Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
          let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
          let D : J → Ici N → ℝ → ℝ := fun β n η =>
            (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
          let G : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
          ∀ d g : J → Ici N → ℝ → ℝ,
          (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧ ContDiffOn ℝ 2 (g β n) (I β n)) →
          (∀ (β : J) (n : Ici N) η, η ∈ I β n →
            derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
            derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
          (∀ (β : J) (n : Ici N),
            d β n (T β n) = D β n (T β n) ∧
            derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
            derivWithin (g β n) (I β n) L * G β n L =
                g β n L * derivWithin (G β n) (I β n) L ∧
            d β n L * derivWithin (g β n) (I β n) L -
                derivWithin (d β n) (I β n) L * g β n L = 1) →
          let A : J → Ici N → ℝ := fun β n =>
            Ψ β n L * derivWithin (g β n) (I β n) L -
              derivWithin (Ψ β n) (I β n) L * g β n L
          let B : J → Ici N → ℝ := fun β n =>
            d β n L * derivWithin (Ψ β n) (I β n) L -
              derivWithin (d β n) (I β n) L * Ψ β n L
          (∀ (β : J) (n : Ici N),
            L < M β n ∧ M β n < T β n ∧ T β n < R β n ∧
            (∀ η ∈ I β n,
              0 < p β n η ∧ 0 < d β n η ∧ 0 < g β n η ∧
              Ψ β n η = A β n * d β n η + B β n * g β n η) ∧
            |B β n| * g β n L ≤ C * Real.exp (-S β n (T β n)) * Real.exp (-c * T β n ^ 2)) ∧
          (∀ A_lim : J → ℝ,
            (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
              |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| < ε) →
            (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ |A_lim β|) →
            ∃ N₂ : ℕ, ∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
              sSup ((fun η => |B β n| * g β n η / (|A β n| * d β n η)) '' Icc L (M β n)) ≤
                C_L * Real.exp (-c * T β n ^ 2 + C * M β n ^ 2)) :=

by
  exact GiantVortex.Internal.recessive_selection_v1

end GiantVortex
end

