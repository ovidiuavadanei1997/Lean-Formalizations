module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Compact closed parameter intervals inside the positive coupling subtype. -/

public section
open Set
namespace GiantVortex.RadialCompactness

theorem isCompact_positive_parameter_Icc (a b : Ioi (0 : ℝ)) :
    IsCompact (Icc a b) := by
  apply Subtype.isCompact_iff.mpr
  have he : Subtype.val '' Icc a b = Icc a.val b.val := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,a.property.trans_le hx.1⟩,hx,rfl⟩
  rw [he]
  exact isCompact_Icc

end GiantVortex.RadialCompactness
end
