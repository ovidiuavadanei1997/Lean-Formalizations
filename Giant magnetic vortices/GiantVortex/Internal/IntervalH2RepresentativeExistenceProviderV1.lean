module

public import GiantVortex.IntervalH2Representatives

public section
open MeasureTheory Set
namespace GiantVortex.Internal

/-- The literal unique-representative gate follows from the complete generic H² construction. -/
theorem intervalH2_existsUnique_representative_v1
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a < b) (u : IntervalH2 F a b) (i : Fin 2) :
    ∃! v : C(Icc a b, F),
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ ht : t ∈ Icc a b, u.val i.castSucc t = v ⟨t, ht⟩ := by
  exact IntervalH2Analysis.existsUnique_representative hab u i

end GiantVortex.Internal
end
