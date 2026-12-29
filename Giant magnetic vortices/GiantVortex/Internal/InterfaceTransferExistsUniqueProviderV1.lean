module

public import GiantVortex.InterfaceJacobiMatrix
public import GiantVortex.GlobalLinearEvolution

public section

namespace GiantVortex.Internal

/-- The actual continuous Jacobi matrix supplies the unique transfer on the
whole Cauchy-state space, characterized by every global classical solution. -/
theorem interface_transfer_existsUnique_v1 :
    ∀ (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ),
      ∃! T : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ),
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
          T (![U.1 s, U.2 s, deriv U.1 s, deriv U.2 s]) =
            ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t] := by
  intro β t s
  obtain ⟨T, hT, huniq⟩ := LinearIVP.existsUnique_linear_transfer
    (InterfaceJacobiMatrix.field β) (InterfaceJacobiMatrix.continuous_field β) t s
  refine ⟨T, fun U hU => hT
    (fun u => ![U.1 u, U.2 u, deriv U.1 u, deriv U.2 u])
    (InterfaceJacobiMatrix.cauchy_hasDerivAt hU), ?_⟩
  intro S hS
  apply huniq S
  intro Z hZ
  obtain ⟨hU, hstate⟩ := InterfaceJacobiMatrix.classical_pair_of_state β Z hZ
  exact (congrArg S (hstate s)).symm.trans
    ((hS ((fun u => Z u 0), (fun u => Z u 1)) hU).trans (hstate t))

end GiantVortex.Internal

end
