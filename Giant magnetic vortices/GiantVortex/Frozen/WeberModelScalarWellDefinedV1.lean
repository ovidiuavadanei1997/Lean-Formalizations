module

import GiantVortex.WeberModelClosedTailScalarInterface
public import GiantVortex.Frozen.WeberModelWellDefinedV1
public import GiantVortex.PrivateWeberModelBigO
public import GiantVortex.PrivateWeberModelCutoff
public import Mathlib.Topology.Constructions.SumProd

public section

open Set Filter Asymptotics
open scoped Topology

namespace GiantVortex

/-- The coefficient-one normalized classical scalar Weber solution exists uniquely on its fixed closed left tail, is positive, and has both source asymptotics. -/
theorem weber_model_scalar_well_defined
    (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Iic (-κ)
    0 < κ ∧
    (∃! D : C(T, ℝ),
      (∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) T (x : ℝ)) ∧
      Tendsto
        (fun x : T => D x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ D : C(T, ℝ),
      ((∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) T (x : ℝ)) ∧
        Tendsto
          (fun x : T => D x /
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      (∀ x : T, 0 < D x) ∧
      ((fun x : T => D x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
        =O[comap (fun x : T => (x : ℝ)) atBot]
          (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
      ((fun x : T =>
          deriv (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩) (x : ℝ) /
            D x - (a / (x : ℝ) - (x : ℝ) / 2))
        =O[comap (fun x : T => (x : ℝ)) atBot]
          (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 3))) :=

by
  exact GiantVortex.weber_model_closed_tail_scalar_well_defined_asymptotics ν

end GiantVortex

end

