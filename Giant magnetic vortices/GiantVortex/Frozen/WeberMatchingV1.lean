module

import GiantVortex.Internal.WeberMatchingProviderV1
public import GiantVortex.Frozen.WeberModelScalarWellDefinedV1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Asymptotics.Defs

public section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace GiantVortex

/-- Complete joint Weber matching statement, with every literal
meaning-carrying body directly inside this single frozen-theorem prefix. -/
theorem weber_matching (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ :=
      1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Iic (-κ)
    let restrictScalar : ∀ (X Y : ℝ), X ≤ Y →
        C(Iic (-X), ℝ) → C(Iic (-Y), ℝ) :=
      fun X Y hXY f =>
        f.comp ⟨(fun x => ⟨(x : ℝ), le_trans x.property (neg_le_neg hXY)⟩),
          continuous_subtype_val.subtype_mk _⟩
    let restrictState : ∀ (X Y : ℝ), X ≤ Y →
        C(Iic (-X), ℝ × ℝ) → C(Iic (-Y), ℝ × ℝ) :=
      fun X Y hXY f =>
        f.comp ⟨(fun x => ⟨(x : ℝ), le_trans x.property (neg_le_neg hXY)⟩),
          continuous_subtype_val.subtype_mk _⟩
    let solution : ∀ (X : ℝ),
        C(Iic (-X), ℝ) → C(Iic (-X), ℝ × ℝ) → Prop :=
      fun X q U => ∀ x : Iic (-X),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
          (U x).2 (Iic (-X)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
          ((((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) + q x) * (U x).1)
          (Iic (-X)) (x : ℝ)
    let dOn : ∀ (D : C(T, ℝ)) (X : ℝ), κ ≤ X → C(Iic (-X), ℝ) :=
      fun D X hX => restrictScalar κ X hX D
    let recessive : ∀ (D : C(T, ℝ)) (X : ℝ), κ ≤ X →
        C(Iic (-X), ℝ × ℝ) → Prop :=
      fun D X hX U => ∃ A : ℝ,
        Tendsto (fun x : Iic (-X) => (U x).1 / dOn D X hX x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)
    let mass : ∀ (X : ℝ), C(Iic (-X), ℝ) → Iic (-X) → ℝ :=
      fun X q x => ∫ t : ℝ in Iic (x : ℝ),
        (Real.sqrt (1 + t ^ 2))⁻¹ *
          |q ⟨min t (-X), min_le_right t (-X)⟩|
    0 < κ ∧
    ∃ D : C(T, ℝ),
    (∀ F : C(T, ℝ),
      ((∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => F ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * F x) T (x : ℝ)) ∧
        Tendsto (fun x : T => F x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ↔
        F = D) ∧
    (∀ x : T, 0 < D x) ∧
    ((fun x : T => D x /
        (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
      =O[comap (fun x : T => (x : ℝ)) atBot]
        (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
    ((fun x : T =>
        deriv (fun t : ℝ => D
          ⟨min t (-κ), min_le_right t (-κ)⟩) (x : ℝ) /
          D x - (a / (x : ℝ) - (x : ℝ) / 2))
      =O[comap (fun x : T => (x : ℝ)) atBot]
        (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 3)) ∧
    ∃ Cν : ℝ, 0 < Cν ∧
    ∃ B : ℝ → ℝ → ℝ,
      (∀ c Cq : ℝ, 0 < c → 0 < Cq → 0 < B c Cq) ∧
      ∀ (X : ℝ) (hX : κ ≤ X) (q : C(Iic (-X), ℝ)),
        IntegrableOn (fun t : ℝ =>
          (Real.sqrt (1 + t ^ 2))⁻¹ *
            |q ⟨min t (-X), min_le_right t (-X)⟩|) (Iic (-X)) →
        ∃ Uminus : C(Iic (-X), ℝ × ℝ),
          solution X q Uminus ∧
          (∀ W : C(Iic (-X), ℝ × ℝ),
            (solution X q W ∧
              Tendsto (fun x : Iic (-X) => (W x).1 / dOn D X hX x)
                (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ↔
              W = Uminus) ∧
          (∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
            (recessive D X hX W ↔ ∃! A : ℝ, W = A • Uminus)) ∧
          (∀ x : Iic (-X),
            |(Uminus x).1 / dOn D X hX x - 1| ≤
              Cν * mass X q x * Real.exp (Cν * mass X q x)) ∧
          (∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
            recessive D X hX W → W ≠ 0 →
            ∃! p : ℝ × C(Iic (-X), ℝ),
              p.1 ≠ 0 ∧
              Tendsto p.2 (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 0) ∧
              (∀ x : Iic (-X),
                (W x).1 = p.1 * dOn D X hX x * (1 + p.2 x)) ∧
              (∀ x : Iic (-X), |p.2 x| ≤
                Cν * mass X q x * Real.exp (Cν * mass X q x))) ∧
          (∀ c Cq : ℝ, 0 < c → 0 < Cq →
            (∀ x : Iic (-X), |q x| ≤ Cq * Real.exp (-c * (x : ℝ) ^ 2)) →
            ∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
              recessive D X hX W → W ≠ 0 →
              ∃ A : ℝ, A ≠ 0 ∧
                Tendsto (fun x : Iic (-X) => (W x).1 / dOn D X hX x)
                  (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A) ∧
                (∀ᶠ x : Iic (-X) in comap (fun x : Iic (-X) => (x : ℝ)) atBot,
                  (W x).1 ≠ 0 ∧
                  |(W x).1 /
                      (A * Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1|
                    ≤ B c Cq / |(x : ℝ)| ^ 2 ∧
                  |(W x).2 / (W x).1 - (a / (x : ℝ) - (x : ℝ) / 2)|
                    ≤ B c Cq / |(x : ℝ)| ^ 3)) ∧
          ∃ (Y : ℝ) (hXY : X ≤ Y),
            (∀ x : Iic (-Y),
              0 < (restrictState X Y hXY Uminus x).1) ∧
            ∀ x0 : Iic (-Y), ∃ Uplus : C(Iic (-Y), ℝ × ℝ),
              solution Y (restrictScalar X Y hXY q) Uplus ∧
              (∀ x : Iic (-Y),
                (Uplus x).1 = (restrictState X Y hXY Uminus x).1 *
                  ∫ s : ℝ in (x0 : ℝ)..(x : ℝ),
                    ((Uminus ⟨min s (-X), min_le_right s (-X)⟩).1)⁻¹ ^ 2) ∧
              (∀ x : Iic (-Y),
                (restrictState X Y hXY Uminus x).1 * (Uplus x).2 -
                  (restrictState X Y hXY Uminus x).2 * (Uplus x).1 = 1) ∧
              (∀ W : C(Iic (-Y), ℝ × ℝ),
                solution Y (restrictScalar X Y hXY q) W →
                ∃! ab : ℝ × ℝ,
                  W = ab.1 • restrictState X Y hXY Uminus + ab.2 • Uplus) ∧
              (∀ c Cq : ℝ, 0 < c → 0 < Cq →
                (∀ x : Iic (-X), |q x| ≤ Cq * Real.exp (-c * (x : ℝ) ^ 2)) →
                ∀ᶠ x : Iic (-Y) in comap (fun x : Iic (-Y) => (x : ℝ)) atBot,
                  |(Uplus x).1 /
                    (-Real.rpow |(x : ℝ)| (-((ν : ℝ) + 1) / 2) *
                      Real.exp (((x : ℝ) ^ 2) / 4)) - 1| ≤
                    B c Cq / |(x : ℝ)| ^ 2) :=

by
  exact GiantVortex.Internal.weber_matching_v1 ν

end GiantVortex

end

