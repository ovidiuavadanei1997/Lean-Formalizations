module

import GiantVortex.Internal.PhysicalNoGrowingChartProviderV1
public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 10.8: the physical radial vortex is exponentially close to the unique
finite left chart at its scalar value at K. The literal ODE, boundary conditions
and Gaussian ball characterize that chart; neither physical tail smallness nor
physical ball membership is assumed. Both errors share the displayed constants. -/
theorem physical_no_growing_chart :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
          ∃ c₀ cBall ε c : ℝ,
            0 < c₀ ∧ c₀ < 1 ∧ 0 < cBall ∧ 0 < ε ∧ 0 < c ∧
            ∀ K : ℝ, ∀ hK : K₀ ≤ K,
              let ha : -1 < K := by linarith only [hK₀, hK]
              let r := ε * (1 + K) ^ (-p)
              let Cph : Ioo (0 : ℝ) 4 → ℝ := fun β => (interfaceOrbit β).1 (-K)
              let I : Ioo (0 : ℝ) 4 → Set ℝ := fun β => {C | |C - Cph β| ≤ c₀ * Cph β}
              ∃ Cpow : ℝ, 0 < Cpow ∧
                ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Cerr : ℝ, 0 < Cerr ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
                    ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
                      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                        let T := Clog * Real.sqrt (Real.log R)
                        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                        let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                        let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                        let Γ₀p : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
                        let V₀ : ℝ → ℝ := fun η => (Γ₀ η) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2)
                        ∃ hKT : K < T, ∃ hTR : T < R,
                          2 * T < R - 1 ∧ Φ K ∈ I β ∧
                          Cerr * Real.exp (-c * T ^ 2) ≤ Cpow / R ^ 2 ∧
                          ∃ D E : C(Ico K R, ℝ),
                            D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 ∧
                            (∃ a : ℝ, 0 < a ∧ Tendsto
                              (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                              (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                            ∃ d dp : ℝ → ℝ,
                              (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                              (∀ x : Ico K R,
                                HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                              let State := IntervalC1.Jet K T × IntervalC1.Jet K T
                              let k : Icc K T := ⟨K, le_rfl, hKT.le⟩
                              let t : Icc K T := ⟨T, hKT.le, le_rfl⟩
                              let φ : State → Icc K T → ℝ := fun z x => IntervalC1.value z.1 x
                              let φp : State → Icc K T → ℝ := fun z x => IntervalC1.velocity z.1 x
                              let H : State → Icc K T → ℝ := fun z x => IntervalC1.value z.2 x
                              let Hp : State → Icc K T → ℝ := fun z x => IntervalC1.velocity z.2 x
                              let γ : State → Icc K T → ℝ := fun z x => Γ₀ x + H z x
                              let γp : State → Icc K T → ℝ := fun z x => Γ₀p x + Hp z x
                              let Sol : ℝ → State → Prop := fun C z =>
                                IntervalGaussian.jetNorm ha cBall p z.1 +
                                  IntervalGaussian.jetNorm ha cBall p z.2 ≤ r ∧ φ z k = C ∧
                                (∃ v q : ℝ → ℝ,
                                  (∀ x : Icc K T, v x = φp z x ∧ q x = γp z x) ∧
                                  (∀ x : Icc K T,
                                    HasDerivWithinAt v
                                      (φp z x / (R - x) + ((γ z x) ^ 2 - (β : ℝ)) * φ z x +
                                        (β : ℝ) * (φ z x) ^ 3) (Icc K T) (x : ℝ) ∧
                                    HasDerivWithinAt q
                                      (γp z x / (R - x) + γ z x / (R - x) ^ 2 +
                                        2 * γ z x * (φ z x) ^ 2) (Icc K T) (x : ℝ))) ∧
                                (Real.sqrt (R - T) * φ z t) * dp T -
                                  (Real.sqrt (R - T) * φp z t -
                                    φ z t / (2 * Real.sqrt (R - T))) * d T = 0 ∧
                                H z t = 0 ∧ Hp z t = 0
                              ∃ Z : ℝ → State,
                                ContDiffOn ℝ 1 Z (I β) ∧
                                (∀ C ∈ I β, Sol C (Z C) ∧ ∀ z : State, Sol C z → z = Z C) ∧
                                ∀ x : Icc K T,
                                  |Φ x - φ (Z (Φ K)) x| + (1 + (x : ℝ))⁻¹ *
                                    |deriv Φ x - φp (Z (Φ K)) x| ≤ Cerr * Real.exp (-c * T ^ 2) ∧
                                  |Γ x - γ (Z (Φ K)) x| + (1 + (x : ℝ))⁻¹ *
                                    |deriv Γ x - γp (Z (Φ K)) x| ≤ Cerr * Real.exp (-c * T ^ 2) :=

by
  exact GiantVortex.Internal.physical_no_growing_chart_v1

end GiantVortex
end

