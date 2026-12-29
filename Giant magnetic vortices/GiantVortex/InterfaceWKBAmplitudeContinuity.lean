module

public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
public import GiantVortex.LeftlineRecessiveStateClassificationV1

/-! Compact uniform endpoint and physical-amplitude bounds, with no
nonemptiness assumption and no supplied positive lower bound. -/

public section
open Set
namespace GiantVortex.InterfaceWKB

theorem endpoint_and_amplitude_bounds (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (L : ℝ) (d : J → ℝ → ℝ) (hd : Continuous (fun β => d β L))
    (hpos : ∀ β, 0 < d β L) :
    Continuous (fun β : J => (interfaceOrbit β).1 (-L) / d β L) ∧
      (∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ β : J, m ≤ d β L ∧ d β L ≤ M) ∧
      (∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ β : J,
        a ≤ (interfaceOrbit β).1 (-L) / d β L ∧ (interfaceOrbit β).1 (-L) / d β L ≤ A) := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hu : Continuous (fun β : J => (interfaceOrbit β).1 (-L)) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J
      (by simpa only [hJ.isClosed.closure_eq] using hJ)).comp (continuous_id.prodMk continuous_const)
  have hupos : ∀ β : J, 0 < (interfaceOrbit β).1 (-L) :=
    fun β => ((interfaceOrbit_characterization β).2.1 (-L)).1
  have ha := LeftlineRecessiveStateClassificationV1.continuous_ratio_compact_positive_bounds
    (isCompact_univ : IsCompact (univ : Set J)) (fun β => (interfaceOrbit β).1 (-L))
    (fun β => d β L) hu.continuousOn hd.continuousOn (fun β _ => hupos β) (fun β _ => hpos β)
  have hb := LeftlineRecessiveStateClassificationV1.continuous_ratio_compact_positive_bounds
    (isCompact_univ : IsCompact (univ : Set J)) (fun β => d β L) (fun _ => (1 : ℝ))
    hd.continuousOn continuousOn_const (fun β _ => hpos β) (fun _ _ => zero_lt_one)
  obtain ⟨m, M, hm, hM, hbounds⟩ := hb.2
  obtain ⟨a, A, ha0, hA0, habounds⟩ := ha.2
  exact ⟨hu.div hd (fun β => (hpos β).ne'),
    ⟨m, M, hm, hM, fun β => by simpa only [div_one] using hbounds β (mem_univ β)⟩,
    ⟨a, A, ha0, hA0, fun β => habounds β (mem_univ β)⟩⟩

end GiantVortex.InterfaceWKB
end
