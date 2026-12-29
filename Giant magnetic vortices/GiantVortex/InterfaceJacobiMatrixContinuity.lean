module

public import GiantVortex.InterfaceJacobiMatrix
public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import Mathlib.Tactic.FunProp

/-! Joint operator continuity of the literal Jacobi equation, derived from the
already proved continuity of the canonical interface backgrounds. -/

public section

namespace GiantVortex.InterfaceJacobiMatrix

/-- On every relatively compact parameter set the actual Jacobi matrix is
jointly continuous in its parameter and real time. -/
theorem field_joint_continuous (J : Set (Set.Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => field z.1.val z.2) := by
  have hΦ := LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ
  have hΓ := LeftlineInterfaceBackgroundJointContinuityV1.gauge_joint_continuous J hJ
  unfold field
  fun_prop

end GiantVortex.InterfaceJacobiMatrix

end
