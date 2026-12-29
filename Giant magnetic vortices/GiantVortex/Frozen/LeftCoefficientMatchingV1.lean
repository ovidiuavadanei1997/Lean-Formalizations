module

import GiantVortex.Internal.LeftCoefficientMatchingProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.IntervalH2V1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

/-- Corollary 6.5: coefficient matching in the order degree then matching
distance, and uniform convergence in the full left scalar graph norm. The
literal scalar zero extension has its two actual weak derivative jets for
every degree at least two; no magnetic extension is made. -/
theorem left_coefficient_matching :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      (∀ (β : J) (n : ℕ) (hn : 2 ≤ n)
          (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n (β.1 : ℝ) U)
          (hmin : ∀ V, RadialAdmissible n (β.1 : ℝ) V →
            radialEnergy n (β.1 : ℝ) U ≤ radialEnergy n (β.1 : ℝ) V),
        let R := radialMagneticRadius hn β.1.property.1 hU hmin
        let F₀ : ℝ → ℝ := fun η => if η < R then U.1 (R - η) else 0
        let F₁ : ℝ → ℝ := fun η => if η < R then -deriv U.1 (R - η) else 0
        let F₂ : ℝ → ℝ := fun η => if η < R then deriv (deriv U.1) (R - η) else 0
        ∀ M : ℝ, 0 < M → ∃ z : IntervalH2 ℝ 0 M,
          z.val 0 =ᵐ[volume.restrict (Icc 0 M)] F₀ ∧
          z.val 1 =ᵐ[volume.restrict (Icc 0 M)] F₁ ∧
          z.val 2 =ᵐ[volume.restrict (Icc 0 M)] F₂) ∧
      ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto
        (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
          (η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L →
        (∀ (N : ℕ) (hN : 2 ≤ N)
            (U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ))
            (hU : ∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n))
            (hmin : ∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
              radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let F : J → Ici N → ℝ → ℝ := fun β n η =>
            if η < R β n then (U β n).1 (R β n - η) else 0
          let F₂ : J → Ici N → ℝ → ℝ := fun β n η =>
            if η < R β n then deriv (deriv (U β n).1) (R β n - η) else 0
          let V : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 + η ^ 2) * (F β n η - (interfaceOrbit β.1).1 (-η))
          let V₂ : J → Ici N → ℝ → ℝ := fun β n η =>
            F₂ β n η - deriv (deriv (interfaceOrbit β.1).1) (-η)
          (∀ (β : J) (n : Ici N),
            MemLp (V β n) 2 (volume.restrict (Ioi L)) ∧
            MemLp (V₂ β n) 2 (volume.restrict (Ioi L))) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            (eLpNorm (V β n) 2 (volume.restrict (Ioi L))).toReal +
              (eLpNorm (V₂ β n) 2 (volume.restrict (Ioi L))).toReal < ε)) ∧
        (∀ αhat : Ioo (0 : ℝ) (1 / 3),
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
          let b : J → Ici N → ℝ := fun β n => 2 * (n : ℕ) / R β n ^ 2
          let coefficient : J → Ici N → ℝ := fun β n =>
            (Real.sqrt (R β n))⁻¹ * A β n * (Real.sqrt (b β n))⁻¹ *
              Real.exp (b β n * L ^ 2 / 2) * L ^ (-(β.1 : ℝ) / (2 * b β n))
          (∀ (β : J) (n : Ici N), L < T β n ∧ T β n < R β n) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            |coefficient β n / Ctail β - 1| ≤ C / L ^ 2 + ε)) :=

by
  exact GiantVortex.Internal.left_coefficient_matching_v1

end GiantVortex
end

