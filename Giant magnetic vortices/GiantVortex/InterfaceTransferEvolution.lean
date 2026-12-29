module

public import GiantVortex.Frozen.InterfaceTransferCharacterizationV1
public import GiantVortex.InterfaceJacobiMatrix
import GiantVortex.GlobalLinearIVP

/-! Actual solution identities for the canonical Jacobi transfer. Each use of
the source-defined map goes through its complete raw-solution characterization. -/

public section

namespace GiantVortex.InterfaceTransferEvolution

local notation "E" => (Fin 4 → ℝ)

/-- The canonical transfer carries every raw classical Cauchy state exactly. -/
theorem apply_cauchy (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceJacobiSolution β U) :
    interfaceTransfer β t s (![U.1 s, U.2 s, deriv U.1 s, deriv U.2 s]) =
      ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t] := by
  exact (interfaceTransfer_characterization β t s (interfaceTransfer β t s)).2 rfl U hU

/-- Transport also applies to every actual global first-order state path. -/
theorem apply_state (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ)
    (Z : ℝ → E) (hZ : ∀ u, HasDerivAt Z (InterfaceJacobiMatrix.field β u (Z u)) u) :
    interfaceTransfer β t s (Z s) = Z t := by
  obtain ⟨hU, hstate⟩ := InterfaceJacobiMatrix.classical_pair_of_state β Z hZ
  exact (congrArg (interfaceTransfer β t s) (hstate s)).symm.trans
    ((apply_cauchy β t s hU).trans (hstate t))

/-- At the initial time the canonical transfer is the identity on every vector. -/
theorem apply_same (β : Set.Ioo (0 : ℝ) 4) (s : ℝ) (z : E) :
    interfaceTransfer β s s z = z := by
  exact (congrArg (fun F : E ≃L[ℝ] E => F z)
    ((interfaceTransfer_characterization β s s (ContinuousLinearEquiv.refl ℝ E)).1
      (fun _ _ => rfl))).symm

/-- Every canonical transfer trajectory satisfies the actual Jacobi state ODE. -/
theorem hasDerivAt_apply (β : Set.Ioo (0 : ℝ) 4) (s : ℝ) (z : E) (t : ℝ) :
    HasDerivAt (fun u => interfaceTransfer β u s z)
      (InterfaceJacobiMatrix.field β t (interfaceTransfer β t s z)) t := by
  obtain ⟨Z, ⟨hinit, hZ⟩, _⟩ := LinearIVP.existsUnique_global_linear_ivp
    (InterfaceJacobiMatrix.field β) (InterfaceJacobiMatrix.continuous_field β) s z
  have hflow : (fun u => interfaceTransfer β u s z) = Z :=
    funext (fun u => (congrArg (interfaceTransfer β u s) hinit).symm.trans
      (apply_state β u s Z hZ))
  simpa only [← hflow] using hZ t

/-- Exact composition holds at every three real times on the full state space. -/
theorem apply_trans (β : Set.Ioo (0 : ℝ) 4) (t r s : ℝ) (z : E) :
    interfaceTransfer β t r (interfaceTransfer β r s z) = interfaceTransfer β t s z := by
  have hcomp : (interfaceTransfer β r s).trans (interfaceTransfer β t r) =
      interfaceTransfer β t s :=
    (interfaceTransfer_characterization β t s _).1 (fun U hU =>
      (congrArg (interfaceTransfer β t r) (apply_cauchy β r s hU)).trans
        (apply_cauchy β t r hU))
  exact congrArg (fun F : E ≃L[ℝ] E => F z) hcomp

end GiantVortex.InterfaceTransferEvolution

end
