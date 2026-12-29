module

public import GiantVortex.Frozen.InterfaceTheoremV1

public section

namespace GiantVortex

/-- The unique affinely normalized interface orbit for `0 < β < 4`. -/
@[expose] noncomputable def interfaceOrbit (β : Set.Ioo (0 : ℝ) 4) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  Classical.choose
    (show ∃! U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution β U from by
      obtain ⟨U, hU, hunique, _hsigns, _hH⟩ :=
        interface_exists_unique (β : ℝ) β.property.1 β.property.2
      exact ⟨U, hU, hunique⟩)

end GiantVortex

end
