module

import GiantVortex.Internal.LeftProjectionProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

/-- Lemma 6.4, including construction and uniqueness of its limiting recessive
frame and the normalized positive interface coefficient. Every finite-frame
limit is uniform in the compact coupling interval. No coefficient-convergence,
WKB error, or limiting-frame existence premise is assumed. -/
theorem left_weber_projection :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto
        (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
          (η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      (∀ (β : J) (η : ℝ), L₀ ≤ η →
        |(interfaceOrbit β.1).1 (-η) /
            (Ctail β * η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2)) - 1| ≤ C / η ^ 2 ∧
        |(-deriv (interfaceOrbit β.1).1 (-η)) / (interfaceOrbit β.1).1 (-η) -
          ((Real.sqrt (β.1 : ℝ) - 1) / (2 * η) - Real.sqrt (β.1 : ℝ) * η)| ≤
            C / η ^ 3) ∧
      ∀ L : ℝ, L₀ ≤ L →
      let p_lim : J → ℝ → ℝ := fun β η =>
        Real.sqrt ((interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ))
      let Q_lim : J → ℝ → ℝ := fun β η =>
        (interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ) +
          (β.1 : ℝ) * (interfaceOrbit β.1).1 (-η) ^ 2
      let D_lim : J → ℝ → ℝ := fun β η =>
        (Real.sqrt (p_lim β η))⁻¹ * Real.exp (-(∫ s in L..η, p_lim β s))
      ∃ d_lim : J → ℝ → ℝ,
        (∀ β : J,
          ContDiffOn ℝ 2 (d_lim β) (Ici L) ∧
          (∀ η ∈ Ici L,
            0 < p_lim β η ∧ 0 < d_lim β η ∧
            derivWithin (derivWithin (d_lim β) (Ici L)) (Ici L) η =
              Q_lim β η * d_lim β η) ∧
          Tendsto (fun η => d_lim β η / D_lim β η) atTop (𝓝 (1 : ℝ)) ∧
          (∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ici L) →
            (∀ η ∈ Ici L, derivWithin (derivWithin f (Ici L)) (Ici L) η =
              Q_lim β η * f η) →
            Tendsto (fun η => f η / D_lim β η) atTop (𝓝 (1 : ℝ)) →
            EqOn f (d_lim β) (Ici L))) ∧
        Continuous (fun β : J => d_lim β L) ∧
        Continuous (fun β : J => derivWithin (d_lim β) (Ici L) L) ∧
        let A_lim : J → ℝ := fun β => (interfaceOrbit β.1).1 (-L) / d_lim β L
        Continuous A_lim ∧
        (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ A_lim β) ∧
        (∀ (β : J) η, η ∈ Ici L →
          (interfaceOrbit β.1).1 (-η) = A_lim β * d_lim β η) ∧
        ∀ αhat : Ioo (0 : ℝ) 1,
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
        ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
        ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
          radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
        let R : J → Ici N → ℝ := fun β n =>
          radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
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
        (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧
          ContDiffOn ℝ 2 (g β n) (I β n)) →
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
        (∀ (β : J) (n : Ici N), L < T β n ∧ T β n < R β n ∧
          ∀ η ∈ I β n, Ψ β n η = A β n * d β n η + B β n * g β n η) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
          |d β n L - d_lim β L| +
          |derivWithin (d β n) (I β n) L - derivWithin (d_lim β) (Ici L) L| +
          |(Real.sqrt (R β n))⁻¹ * A β n * d β n L - A_lim β * d_lim β L| +
          |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| +
          (Real.sqrt (R β n))⁻¹ * |B β n| *
            (|g β n L| + |derivWithin (g β n) (I β n) L|) +
          |(Real.sqrt (R β n))⁻¹ * Ψ β n L - (interfaceOrbit β.1).1 (-L)| +
          |(Real.sqrt (R β n))⁻¹ * derivWithin (Ψ β n) (I β n) L +
            deriv (interfaceOrbit β.1).1 (-L)| < ε) :=

by
  exact GiantVortex.Internal.left_weber_projection_v1

end GiantVortex
end

