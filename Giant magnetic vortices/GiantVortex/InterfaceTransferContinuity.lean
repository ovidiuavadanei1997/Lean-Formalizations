module

public import GiantVortex.InterfaceTransferEvolution
import GiantVortex.InterfaceJacobiMatrixContinuity
import GiantVortex.LinearIVPGlobalParameterContinuity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Operator-norm parameter continuity of the actual canonical Jacobi transfer,
derived from the general Gronwall estimate and its full solution characterization. -/

public section

namespace GiantVortex.InterfaceTransferContinuity

/-- On every relatively compact parameter set, the canonical exact transfer is
continuous in operator norm for every pair of real times, without ordering. -/
theorem continuous (J : Set (Set.Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) (t s : ℝ) :
    Continuous (fun β : J => (interfaceTransfer β.val t s).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro z
  exact LinearIVP.continuous_linear_paths_of_same_initial
    (A := fun (β : J) u => InterfaceJacobiMatrix.field β.val u)
    (f := fun (β : J) u => interfaceTransfer β.val u s z)
    (InterfaceJacobiMatrix.field_joint_continuous J hJ)
    (fun β u => InterfaceTransferEvolution.hasDerivAt_apply β.val s z u)
    (fun β => InterfaceTransferEvolution.apply_same β.val s z) t

/-- Continuous initial vectors remain continuous after exact transfer. This is
the form used for the manuscript's parameter-dependent left endpoint vector. -/
theorem continuous_apply (J : Set (Set.Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) (t s : ℝ)
    (v : J → (Fin 4 → ℝ)) (hv : Continuous v) :
    Continuous (fun β : J => interfaceTransfer β.val t s (v β)) := by
  exact (continuous J hJ t s).clm_apply hv

end GiantVortex.InterfaceTransferContinuity

end
