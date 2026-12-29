module

import GiantVortex.Internal.WeberModelWellDefinedProviderV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Basic

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- The coefficient-one normalized classical Weber model state exists uniquely
on its fixed actual negative ray; every such raw state has positive position. -/
theorem weber_model_well_defined (ν : Set.Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Set.Iic (-κ)
    (∃! U : ContinuousMap T (ℝ × ℝ),
      (∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).1)
          (U x).2 T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (U x).1) T (x : ℝ)) ∧
      Tendsto
        (fun x : T => (U x).1 /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (Filter.comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ U : ContinuousMap T (ℝ × ℝ),
      ((∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).1)
          (U x).2 T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (U x).1) T (x : ℝ)) ∧
        Tendsto
          (fun x : T => (U x).1 /
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (Filter.comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      ∀ x : T, 0 < (U x).1) :=

by
  exact GiantVortex.Internal.weber_model_well_defined_v1 ν

end GiantVortex

end

