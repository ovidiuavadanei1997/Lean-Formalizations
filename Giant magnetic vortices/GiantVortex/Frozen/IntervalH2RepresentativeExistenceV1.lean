module

import GiantVortex.Internal.IntervalH2RepresentativeExistenceProviderV1
public import GiantVortex.Frozen.IntervalH2V1
public import Mathlib.Topology.ContinuousMap.Basic

public section
open MeasureTheory Set
namespace GiantVortex

/-- Unique continuous representatives of the value and first weak derivative on a finite interval. -/
theorem intervalH2_existsUnique_representative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a < b) (u : IntervalH2 F a b) (i : Fin 2) :
    ∃! v : C(Icc a b, F),
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ ht : t ∈ Icc a b, u.val i.castSucc t = v ⟨t, ht⟩ :=

by exact GiantVortex.Internal.intervalH2_existsUnique_representative_v1 hab u i

end GiantVortex
end

