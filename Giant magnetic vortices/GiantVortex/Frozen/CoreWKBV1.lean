module

import GiantVortex.Internal.CoreWKBProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set MeasureTheory
namespace GiantVortex

/-- Proposition 5.4: the finite-radius core Weber expansion and its uniform
normalized derivative error, under the source's nonzero uniform coefficient
limit. The exact finite-n slope and normalization coefficient are retained. -/
theorem core_weber_asymptotics :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L →
      ∀ α αhat : Ioo (0 : ℝ) (1 / 3), (α : ℝ) < (αhat : ℝ) →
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
          let b : J → Ici N → ℝ := fun β n => 2 * (n : ℕ) / R β n ^ 2
          let coefficient : J → Ici N → ℝ := fun β n =>
            (Real.sqrt (R β n))⁻¹ * A β n * (Real.sqrt (b β n))⁻¹ *
              Real.exp (b β n * L ^ 2 / 2) * L ^ (-(β.1 : ℝ) / (2 * b β n))
          ∀ A_lim : J → ℝ,
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| < ε) →
          (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ |A_lim β|) →
          ∃ r : J → Ici N → ℝ → ℝ, ∃ N₂ : ℕ,
            (∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
              L < M β n ∧ M β n < T β n ∧ T β n < R β n ∧
              ContDiffOn ℝ 1 (r β n) (Icc (-M β n) (-L)) ∧
              ∀ y ∈ Icc (-M β n) (-L),
                (U β n).1 (R β n + y) =
                  coefficient β n * |y| ^ (((β.1 : ℝ) / b β n - 1) / 2) *
                    Real.exp (-b β n * y ^ 2 / 2) * (1 + r β n y)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N₃ : ℕ, ∀ (β : J) (n : Ici N),
              max N₂ N₃ ≤ (n : ℕ) → ∀ y ∈ Icc (-M β n) (-L),
                |r β n y| + |derivWithin (r β n) (Icc (-M β n) (-L)) y| / p β n (-y) ≤
                  C / L ^ 2 + ε) :=

by
  exact GiantVortex.Internal.core_weber_asymptotics_v1

end GiantVortex
end

