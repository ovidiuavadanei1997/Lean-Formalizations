module

import GiantVortex.Internal.InterfaceLeftLineProviderV1
public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Compactness.Compact

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- The complete left-endpoint lemma: exact raw Cauchy data, including finite
scalar ratio zero, form a line with one continuous first-coordinate-one vector
and estimates uniform over every compact subset of the parameter interval. -/
theorem interface_left_line :
    let leftData : Set.Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β Y => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧
        Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-Y), U.2 (-Y), deriv U.1 (-Y), deriv U.2 (-Y)]}
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J →
      ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ Y : ℝ, Y₀ ≤ Y →
          ∃ ell : J → (Fin 4 → ℝ),
            Continuous ell ∧
            ∀ β : J,
              ell β 0 = 1 ∧
              leftData β.val Y =
                (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) ∧
              Module.finrank ℝ
                (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ))) = 1 ∧
              |ell β 1| ≤ C * Real.exp (-c * Y ^ 2) ∧
              |ell β 2 -
                (Real.sqrt (β.val : ℝ) * Y -
                  (Real.sqrt (β.val : ℝ) - 1) / (2 * Y))| ≤ C / Y ^ 3 ∧
              |ell β 3| ≤ C * Real.exp (-c * Y ^ 2) :=

by
  exact GiantVortex.Internal.interface_left_line_v1

end GiantVortex

end

