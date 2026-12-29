module

public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Data.Fin.VecNotation

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- Actual right-decaying Jacobi Cauchy data. The derivative entries are
formed only under the literal classical Jacobi witness condition. -/
@[expose] def interfaceRightData
    (β : Set.Ioo (0 : ℝ) 4) (Y : ℝ) : Set (Fin 4 → ℝ) :=
  {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
    InterfaceJacobiSolution β U ∧
    Tendsto U.1 atTop (𝓝 0) ∧
    Tendsto U.2 atTop (𝓝 0) ∧
    z = ![U.1 Y, U.2 Y, deriv U.1 Y, deriv U.2 Y]}

end GiantVortex

end
