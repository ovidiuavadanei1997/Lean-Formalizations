module

import GiantVortex.Internal.AsymptoticShapeProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.IntervalH2V1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

/-- Theorem 1.2. Fixed-window convergence, scalar level positions and widths,
the normal overlap, superconducting comparison and the three interface tails. -/
theorem asymptotic_shape :
    ∀ β : Ioo (0 : ℝ) 4,
    (∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            ∃ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M,
              V.val 0 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) ∧
              V.val 1 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) ∧
              ‖V.val‖ ≤ C / R) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → ∃! y : ℝ, (interfaceOrbit β).1 y = θ) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ n : ℕ, 1 ≤ n →
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
          (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
            ∃! u : ℝ, 0 < u ∧ U.1 u = θ) ∧
    (∀ y₁ y₂ : ℝ, (interfaceOrbit β).1 y₁ < (interfaceOrbit β).1 y₂ → 0 < y₂ - y₁) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            (∀ θ ∈ Icc ε (1 - ε), ∀ y u : ℝ, (interfaceOrbit β).1 y = θ →
              0 < u → U.1 u = θ → |u - R - y| ≤ C / R) ∧
            (∀ θ₁ θ₂ : ℝ, ε ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 1 - ε →
              ∀ y₁ y₂ u₁ u₂ : ℝ, (interfaceOrbit β).1 y₁ = θ₁ → (interfaceOrbit β).1 y₂ = θ₂ →
              0 < u₁ → U.1 u₁ = θ₁ → 0 < u₂ → U.1 u₂ = θ₂ →
              |(u₂ - u₁) - (y₂ - y₁)| ≤ C / R)) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            a * Real.sqrt (n : ℝ) ≤ R ∧ R ≤ b * Real.sqrt (n : ℝ)) ∧
    (∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H := fun y => 1 - U.1 (R + y)
            let g := (interfaceOrbit β).2
            let h := fun y => 1 - (interfaceOrbit β).1 y
            ∀ y : ℝ, K ≤ y →
              |Γ y - g y| + |deriv Γ y - deriv g y| + |deriv (deriv Γ) y - deriv (deriv g) y| +
              (|H y - h y| + |deriv H y - deriv h y| + |deriv (deriv H) y - deriv (deriv h) y|)
                ≤ C / R * Real.exp (-c * y)) ∧
    (∃ Cβ : ℝ, 0 < Cβ ∧
      (∀ α : Ioo (0 : ℝ) (1 / 3), ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            L < R ^ (α : ℝ) ∧ R ^ (α : ℝ) < R ∧
            ∀ y : ℝ, L ≤ -y → -y ≤ R ^ (α : ℝ) →
              |U.1 (R + y) / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
                Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ ε) ∧
      (∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ y : ℝ, L ≤ -y →
        |(interfaceOrbit β).1 y / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ C / |y| ^ 2)) ∧
    (∃ G H δ C Y : ℝ, 0 < G ∧ 0 < H ∧ 0 < δ ∧ 0 < C ∧ ∀ y : ℝ, Y ≤ y →
      |(interfaceOrbit β).2 y / (G * Real.exp (-Real.sqrt 2 * y)) - 1| +
      |(1 - (interfaceOrbit β).1 y) / (H * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)) - 1| ≤
        C * Real.exp (-δ * y)) :=

by exact GiantVortex.Internal.asymptotic_shape_v1

end GiantVortex
end

