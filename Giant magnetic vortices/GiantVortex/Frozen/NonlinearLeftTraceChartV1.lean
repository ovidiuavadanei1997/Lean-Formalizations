module

import GiantVortex.Internal.NonlinearLeftTraceChartProviderV1
public import GiantVortex.HalfLineWeightedJetBasic
public import GiantVortex.Frozen.HalfLineGaussianDerivativeWeightV1
public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

public section
open Set Filter
open scoped Topology
namespace GiantVortex

set_option backward.isDefEq.respectTransparency false in
/-- The complete nonlinear left chart, with its original Gaussian uniqueness
ball distinguished from the weaker Gaussian rate in the output estimates.
Ambient parameter maps are used only on the displayed closed parameter sets.
The local solution predicates below are the literal ODE/boundary/ball classes. -/
theorem nonlinear_left_trace_chart :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
          ∃ c₀ cBall cOut ε : ℝ,
            0 < c₀ ∧ c₀ < 1 ∧ 0 < cOut ∧ cOut < cBall ∧ 0 < ε ∧
            ∀ K : ℝ, ∀ hK : K₀ ≤ K,
              let ha : -1 < K := by linarith only [hK₀, hK]
              let w₀ := HalfLineGaussian.weight ha cBall p
              let w₁ := HalfLineGaussian.derivativeWeight ha cBall p
              let State := WithLp 1 ((HalfLineC1.Jet K w₀ w₁) × (HalfLineC1.Jet K w₀ w₁))
              let k : Ici K := ⟨K, le_rfl⟩
              let r := ε * (1 + K) ^ (-p)
              let Cph : J → ℝ := fun β => (interfaceOrbit β.val).1 (-K)
              let I : J → Set ℝ := fun β => {C | |C - Cph β| ≤ c₀ * Cph β}
              let φ : State → Ici K → ℝ := fun z x => HalfLineC1.value z.fst x
              let φp : State → Ici K → ℝ := fun z x => HalfLineC1.velocity z.fst x
              let g : State → Ici K → ℝ := fun z x => HalfLineC1.value z.snd x
              let gp : State → Ici K → ℝ := fun z x => HalfLineC1.velocity z.snd x
              let γ : J → State → Ici K → ℝ := fun β z x => Real.sqrt (β.val : ℝ) * x + g z x
              let γp : J → State → Ici K → ℝ := fun β z x => Real.sqrt (β.val : ℝ) + gp z x
              let Sol : J → ℝ → State → Prop := fun β C z =>
                ‖z‖ ≤ r ∧ φ z k = C ∧
                (∃ v q : ℝ → ℝ,
                  (∀ x : Ici K, v x = φp z x ∧ q x = γp β z x) ∧
                  (∀ x : Ici K,
                    HasDerivWithinAt v
                      (((γ β z x) ^ 2 - (β.val : ℝ)) * φ z x + (β.val : ℝ) * (φ z x) ^ 3)
                      (Ici K) (x : ℝ) ∧
                    HasDerivWithinAt q (2 * γ β z x * (φ z x) ^ 2) (Ici K) (x : ℝ))) ∧
                Tendsto (φ z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                Tendsto (g z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                Tendsto (gp z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0)
              let θ : J → State → (Fin 4 → ℝ) := fun β z =>
                ![φ z k, γ β z k, -φp z k, -γp β z k]
              let dθ : State → (Fin 4 → ℝ) := fun z => ![φ z k, g z k, -φp z k, -gp z k]
              let leftData : Ioo (0 : ℝ) 4 → Set (Fin 4 → ℝ) := fun β =>
                {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
                  InterfaceJacobiSolution β U ∧
                  (∃ A : ℝ,
                    Tendsto (fun y : ℝ => U.1 y /
                      (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
                        Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
                  Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
                  z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
              ∃ Z dZ : J → ℝ → State,
                (∀ β : J,
                  ContDiffOn ℝ 1 (Z β) (I β) ∧ ContinuousOn (dZ β) (I β) ∧
                  (∀ C ∈ I β,
                    0 < C ∧ HasDerivWithinAt (Z β) (dZ β C) (I β) C ∧
                    HasDerivWithinAt (fun t => θ β (Z β t)) (dθ (dZ β C)) (I β) C ∧
                    Sol β C (Z β C) ∧ (∀ z : State, Sol β C z → z = Z β C))) ∧
                ContinuousOn (fun t : J × ℝ => θ t.1 (Z t.1 t.2)) {t | t.2 ∈ I t.1} ∧
                ContinuousOn (fun t : J × ℝ => dθ (dZ t.1 t.2)) {t | t.2 ∈ I t.1} ∧
                (∀ β : J,
                  (∀ x : Ici K,
                    φ (Z β (Cph β)) x = (interfaceOrbit β.val).1 (-(x : ℝ)) ∧
                    γ β (Z β (Cph β)) x = (interfaceOrbit β.val).2 (-(x : ℝ))) ∧
                  Set.range (fun t : ℝ => t • dθ (dZ β (Cph β))) = leftData β.val) ∧
                ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Ccmp Cparam : ℝ, 0 < Ccmp ∧ 0 < Cparam ∧
                    ∃ N : ℕ, ∃ hN : 2 ≤ N,
                      (∀ β : J, ∀ C ∈ I β, ∀ x : Ici K,
                        |φ (dZ β C) x| + |g (dZ β C) x| + (1 + (x : ℝ))⁻¹ *
                          (|φp (dZ β C) x| + |gp (dZ β C) x|) ≤
                          Cparam * HalfLineGaussian.weight ha cOut p x) ∧
                      ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
                        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β.val U,
                        ∀ hmin : (∀ V, RadialAdmissible n β.val V →
                          radialEnergy n β.val U ≤ radialEnergy n β.val V),
                          let R := radialMagneticRadius (hN.trans hn) β.val.property.1 hU hmin
                          let Λ := Clog * Real.sqrt (Real.log R)
                          let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                          let Γ₀p : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
                          let P : ℝ → ℝ := fun η => Γ₀ η - Real.sqrt (β.val : ℝ) * η
                          let Pp : ℝ → ℝ := fun η => Γ₀p η - Real.sqrt (β.val : ℝ)
                          let V₀ : ℝ → ℝ := fun η => (Γ₀ η) ^ 2 - (β.val : ℝ) - 1 / (4 * (R - η) ^ 2)
                          ∃ hKΛ : K < Λ, ∃ hΛR : Λ < R, 2 * Λ < R - 1 ∧
                            let hKR : K < R := hKΛ.trans hΛR
                            ∃ D E : C(Ico K R, ℝ),
                              D ⟨K, le_rfl, hKR⟩ = 1 ∧ (∀ x : Ico K R, 0 < D x) ∧
                              (∃ a : ℝ, 0 < a ∧
                                Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                              ∃ d dp : ℝ → ℝ,
                                (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                                (∀ x : Ico K R,
                                  HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                  HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                                let FinState := (IntervalC1.Jet K Λ) × (IntervalC1.Jet K Λ)
                                let kf : Icc K Λ := ⟨K, le_rfl, hKΛ.le⟩
                                let lf : Icc K Λ := ⟨Λ, hKΛ.le, le_rfl⟩
                                let φn : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.value z.1 x
                                let φnp : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.velocity z.1 x
                                let H : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.value z.2 x
                                let Hp : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.velocity z.2 x
                                let γn : FinState → Icc K Λ → ℝ := fun z x => Γ₀ x + H z x
                                let γnp : FinState → Icc K Λ → ℝ := fun z x => Γ₀p x + Hp z x
                                let Soln : ℝ → FinState → Prop := fun C z =>
                                  IntervalGaussian.jetNorm ha cBall p z.1 +
                                    IntervalGaussian.jetNorm ha cBall p z.2 ≤ r ∧ φn z kf = C ∧
                                  (∃ v q : ℝ → ℝ,
                                    (∀ x : Icc K Λ, v x = φnp z x ∧ q x = γnp z x) ∧
                                    (∀ x : Icc K Λ,
                                      HasDerivWithinAt v
                                        (φnp z x / (R - x) + ((γn z x) ^ 2 - (β.val : ℝ)) * φn z x +
                                          (β.val : ℝ) * (φn z x) ^ 3) (Icc K Λ) (x : ℝ) ∧
                                      HasDerivWithinAt q
                                        (γnp z x / (R - x) + γn z x / (R - x) ^ 2 +
                                          2 * γn z x * (φn z x) ^ 2) (Icc K Λ) (x : ℝ))) ∧
                                  (Real.sqrt (R - Λ) * φn z lf) * dp Λ -
                                    (Real.sqrt (R - Λ) * φnp z lf -
                                      φn z lf / (2 * Real.sqrt (R - Λ))) * d Λ = 0 ∧
                                  H z lf = 0 ∧ Hp z lf = 0
                                let θn : FinState → (Fin 4 → ℝ) := fun z =>
                                  ![φn z kf, γn z kf, -φnp z kf, -γnp z kf]
                                ∃ Zn : ℝ → FinState,
                                  ContDiffOn ℝ 1 Zn (I β) ∧
                                  (∀ C ∈ I β,
                                    Soln C (Zn C) ∧ (∀ z : FinState, Soln C z → z = Zn C) ∧
                                    |φnp (Zn C) kf / C - φp (Z β C) k / C| ≤ Ccmp / R ∧
                                    (∀ x : Icc K Λ,
                                      let xh : Ici K := ⟨(x : ℝ), x.property.1⟩
                                      |φn (Zn C) x - φ (Z β C) xh| + (1 + (x : ℝ))⁻¹ *
                                        |φnp (Zn C) x - φp (Z β C) xh| ≤
                                        Ccmp / R * HalfLineGaussian.weight ha cOut p xh ∧
                                      |γn (Zn C) x - γ β (Z β C) xh - P x| + (1 + (x : ℝ))⁻¹ *
                                        |γnp (Zn C) x - γp β (Z β C) xh - Pp x| ≤
                                        Ccmp / R * HalfLineGaussian.weight ha cOut p xh)) ∧
                                  (⨆ C : I β, ‖θn (Zn C.val) - θ β (Z β C.val)‖) ≤ Ccmp / R :=

by
  exact GiantVortex.Internal.nonlinear_left_trace_chart_v1

end GiantVortex
end

