module

public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Positivity on the compact coupling set gives one positive lower bound
for every amplitude in the phase interval. No nonemptiness assumption is
introduced. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_phase_interval_lower_bound (J : Set (Ioo (0:ℝ) 4))
    (hJ : IsCompact J) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ J, ∀ C : ℝ,
      |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 → δ ≤ C := by
  have hc : Continuous (fun β : J => (interfaceOrbit β.val).1 (-K)) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ.closure).comp
      (continuous_id.prodMk continuous_const)
  have hco : ContinuousOn (fun β : Ioo (0:ℝ) 4 => (interfaceOrbit β).1 (-K)) J :=
    continuousOn_iff_continuous_domRestrict.mpr hc
  obtain ⟨a,ha,hbound⟩ := hJ.exists_forall_le' hco
    (fun β _ => ((interfaceOrbit_characterization β).2.1 (-K)).1)
  refine ⟨a/2,half_pos ha,?_⟩
  intro β hβ C hC
  have hlow := (abs_le.mp hC).1
  linarith only [hbound β hβ,hlow]

end GiantVortex.NonlinearLeft
end
