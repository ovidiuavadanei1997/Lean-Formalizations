module

public import GiantVortex.Frozen.InterfaceTransferExistsUniqueV1

public section

namespace GiantVortex

/-- The exact transfer of the canonical interface Jacobi equation. Its unique
characterization on every global classical solution fixes the whole map. -/
@[expose] noncomputable def interfaceTransfer
    (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ) :
    (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  Classical.choose (interface_transfer_existsUnique β t s)

end GiantVortex

end
