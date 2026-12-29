module

import GiantVortex.Internal.InterfaceTransferExistsUniqueProviderV1
public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Fin.VecNotation

public section

namespace GiantVortex

/-- The transfer of the literal interface Jacobi equation is uniquely determined
on the full Cauchy-state space by its action on every classical global solution.
It is an invertible continuous linear map for every pair of real times. -/
theorem interface_transfer_existsUnique :
    ∀ (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ),
      ∃! T : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ),
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
          T (![U.1 s, U.2 s, deriv U.1 s, deriv U.2 s]) =
            ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t] :=

by exact GiantVortex.Internal.interface_transfer_existsUnique_v1

end GiantVortex

end

