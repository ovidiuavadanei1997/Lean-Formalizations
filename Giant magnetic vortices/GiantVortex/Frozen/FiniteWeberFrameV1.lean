module

import GiantVortex.Internal.FiniteWeberFrameProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set MeasureTheory
namespace GiantVortex

/-- Lemma 5.2: the exact finite Weber basis, with the terminal recessive
normalization, the rescaled initial growing normalization, unit Wronskian,
uniform value and normalized derivative errors, and unique representation
of every solution on the physical overlap interval. -/
theorem finite_weber_frame :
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
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let p : ℝ → ℝ := fun η =>
            Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
          let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
          let G : ℝ → ℝ := fun η =>
            (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
          L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
            ∃ d g e_d e_g : ℝ → ℝ,
              ContDiffOn ℝ 2 d I ∧ ContDiffOn ℝ 2 g I ∧
              ContDiffOn ℝ 1 e_d I ∧ ContDiffOn ℝ 1 e_g I ∧
              (∀ η ∈ I,
                derivWithin (derivWithin d I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * d η ∧
                derivWithin (derivWithin g I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * g η ∧
                d η * derivWithin g I η - derivWithin d I η * g η = 1 ∧
                0 < d η ∧ 0 < g η ∧
                d η = D η * (1 + e_d η) ∧
                g η = G η * (1 + e_g η) ∧
                |e_d η| + |e_g η| +
                    |derivWithin e_d I η| / p η + |derivWithin e_g I η| / p η +
                    |derivWithin d I η / (p η * D η) + 1| +
                    |derivWithin g I η / (p η * G η) - 1| ≤ C / L ^ 2) ∧
              d T = D T ∧ derivWithin d I T = derivWithin D I T ∧
              derivWithin g I L * G L = g L * derivWithin G I L ∧
              (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F I →
                (∀ η ∈ I, derivWithin (derivWithin F I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * F η) →
                ∃! A : ℝ × ℝ, ∀ η ∈ I, F η = A.1 * d η + A.2 * g η) :=

by
  exact GiantVortex.Internal.finite_weber_frame_v1

end GiantVortex
end

