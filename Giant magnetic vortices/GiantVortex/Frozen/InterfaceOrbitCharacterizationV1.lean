module

import GiantVortex.Internal.InterfaceOrbitCharacterizationProviderV1
public import GiantVortex.Frozen.InterfaceOrbitV1

public section

namespace GiantVortex

/-- Complete source characterization and qualitative properties of the
unique affinely normalized interface pair, on the entire valid carrier. -/
theorem interfaceOrbit_characterization (β : Set.Ioo (0 : ℝ) 4) :
    (∀ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution β U ↔ U = interfaceOrbit β) ∧
    (∀ y : ℝ,
      0 < (interfaceOrbit β).1 y ∧ (interfaceOrbit β).1 y < 1 ∧
      0 < deriv (interfaceOrbit β).1 y ∧ 0 < (interfaceOrbit β).2 y ∧
      -Real.sqrt (β : ℝ) < deriv (interfaceOrbit β).2 y ∧
      deriv (interfaceOrbit β).2 y < 0 ∧
      0 < deriv (deriv (interfaceOrbit β).2) y) ∧
    (∀ y : ℝ,
      (deriv (interfaceOrbit β).1 y) ^ 2 +
        (1 / 2 : ℝ) * (deriv (interfaceOrbit β).2 y) ^ 2 =
      (interfaceOrbit β).2 y ^ 2 * (interfaceOrbit β).1 y ^ 2 +
        ((β : ℝ) / 2) * (1 - (interfaceOrbit β).1 y ^ 2) ^ 2) :=

by exact GiantVortex.Internal.interfaceOrbit_characterization_v1

end GiantVortex

end

