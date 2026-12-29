module

import GiantVortex.Internal.InterfaceTransferCharacterizationProviderV1
public import GiantVortex.Frozen.InterfaceTransferV1

public section

namespace GiantVortex

/-- The complete source characterization, including uniqueness among all
continuous linear equivalences and transport of every raw classical pair. -/
theorem interfaceTransfer_characterization
    (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ)
    (T : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) :
    (∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
      T (![U.1 s, U.2 s, deriv U.1 s, deriv U.2 s]) =
        ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t]) ↔
      T = interfaceTransfer β t s :=

by exact GiantVortex.Internal.interfaceTransfer_characterization_v1 β t s T

end GiantVortex

end

