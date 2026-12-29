module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Compact parameter sets can be enclosed in compact order intervals without an interval premise. -/

public section
open Set
namespace GiantVortex

/-- Every compact subset of the valid coupling interval has a compact order-connected enclosure. -/
theorem exists_compact_ordConnected_enclosure (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ J' : Set (Ioo (0 : ℝ) 4), IsCompact J' ∧ OrdConnected J' ∧ J ⊆ J' := by
  rcases J.eq_empty_or_nonempty with h | h
  · exact ⟨∅, isCompact_empty, ordConnected_empty, h ▸ Subset.rfl⟩
  obtain ⟨a, ha⟩ := hJ.exists_isLeast h
  obtain ⟨b, hb⟩ := hJ.exists_isGreatest h
  refine ⟨Icc a b, ?_, ordConnected_Icc, fun _ hx => ⟨ha.2 hx, hb.2 hx⟩⟩
  apply Subtype.isCompact_iff.mpr
  have he : Subtype.val '' Icc a b = Icc a.val b.val := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, a.property.1.trans_le hx.1, hx.2.trans_lt b.property.2⟩, hx, rfl⟩
  rw [he]
  exact isCompact_Icc

end GiantVortex
end
