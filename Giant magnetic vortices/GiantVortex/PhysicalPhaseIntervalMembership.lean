module

public import GiantVortex.RadialUniformBoundaryValues
import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import Mathlib.Topology.Order.Compact

/-! Uniform membership of the actual boundary amplitude in the original
phase interval, for every prescribed positive relative width. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_physical_phase_membership
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (K c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      |U.1 (R - K) - (interfaceOrbit β).1 (-K)| ≤ c₀ * (interfaceOrbit β).1 (-K) := by
  have hc : Continuous (fun β : J => (interfaceOrbit β.val).1 (-K)) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ.closure).comp
      (continuous_id.prodMk continuous_const)
  have hco : ContinuousOn (fun β : Ioo (0 : ℝ) 4 => (interfaceOrbit β).1 (-K)) J :=
    continuousOn_iff_continuous_domRestrict.mpr hc
  obtain ⟨a, ha, hbound⟩ := hJ.exists_forall_le' hco
    (fun β _ => ((interfaceOrbit_characterization β).2.1 (-K)).1)
  obtain ⟨N, hN, hconv⟩ := RadialCompactness.exists_uniform_boundary_value_cutoff
    J hJ |K| (abs_nonneg K) (c₀ * a) (mul_pos hc₀ ha)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin R
  have hclose := hconv ⟨β, hβ⟩ n hn U hU hmin (-K)
    ⟨neg_le_neg (le_abs_self K), neg_le_abs K⟩
  have hscalar : |U.1 (R - K) - (interfaceOrbit β).1 (-K)| ≤ c₀ * a := by
    simpa only [R, sub_eq_add_neg] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans hclose.le
  exact hscalar.trans (mul_le_mul_of_nonneg_left (hbound β hβ) hc₀.le)

end GiantVortex.NonlinearLeft
end
