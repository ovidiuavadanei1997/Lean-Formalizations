module

public import GiantVortex.ScalarReductionOfOrder

/-! Localize reduction of order to finite intervals to retain the full
half-open regular-origin domain, including the left endpoint. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarReductionOfOrder

theorem companion_jets_on_Ico {K R x : ℝ} {V d dp : ℝ → ℝ}
    (hd : ∀ y ∈ Ico K R, HasDerivWithinAt d (dp y) (Ico K R) y)
    (hdp : ∀ y ∈ Ico K R, HasDerivWithinAt dp (V y*d y) (Ico K R) y)
    (hne : ∀ y ∈ Ico K R, d y ≠ 0) (hx : x ∈ Ico K R) :
    HasDerivWithinAt (companion d K) (companionJet d dp K x) (Ico K R) x ∧
      HasDerivWithinAt (companionJet d dp K) (V x*companion d K x) (Ico K R) x :=
  (exists_between hx.2).elim (fun T hT =>
    have hsub : Icc K T ⊆ Ico K R := fun _ hy => ⟨hy.1, hy.2.trans_lt hT.2⟩
    have hdf : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y :=
      fun y hy => (hd y (hsub hy)).mono hsub
    have hdpf : ∀ y ∈ Icc K T, HasDerivWithinAt dp (V y*d y) (Icc K T) y :=
      fun y hy => (hdp y (hsub hy)).mono hsub
    have hnf : ∀ y ∈ Icc K T, d y ≠ 0 := fun y hy => hne y (hsub hy)
    have hmem : Icc K T ∈ 𝓝[Ico K R] x :=
      mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT.1))) (fun _ hy => ⟨hy.1.1, hy.2.le⟩)
    ⟨(hasDerivWithinAt_companion hdf hnf ⟨hx.1, hT.1.le⟩).mono_of_mem_nhdsWithin hmem,
      (hasDerivWithinAt_companionJet hdf hdpf hnf ⟨hx.1, hT.1.le⟩).mono_of_mem_nhdsWithin hmem⟩)

end GiantVortex.ScalarReductionOfOrder
end
