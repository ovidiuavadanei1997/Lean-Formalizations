module

import GiantVortex.Internal.BoundedInterfaceKernelProviderV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- Every bounded classical Jacobi field of the canonical interface is one
common translation multiple; the source's two normalizations force zero. -/
theorem bounded_interface_kernel :
    ∀ (β : Set.Ioo (0 : ℝ) 4) (V : (ℝ → ℝ) × (ℝ → ℝ)),
    ContDiff ℝ 2 V.1 → ContDiff ℝ 2 V.2 →
    (∀ y : ℝ, deriv (deriv V.1) y =
      ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) * V.1 y +
        2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * V.2 y) →
    (∀ y : ℝ, deriv (deriv V.2) y =
      4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * V.1 y +
        2 * (interfaceOrbit β).1 y ^ 2 * V.2 y) →
    (∃ M : ℝ, ∀ y : ℝ, |V.1 y| + |V.2 y| ≤ M) →
    (∃ a : ℝ, ∀ y : ℝ,
      V.1 y = a * deriv (interfaceOrbit β).1 y ∧
      V.2 y = a * deriv (interfaceOrbit β).2 y) ∧
    ((Tendsto V.2 atBot (𝓝 0) ∧ Tendsto (deriv V.2) atBot (𝓝 0)) →
      V = (0, 0)) :=

by exact GiantVortex.Internal.bounded_interface_kernel_v1

end GiantVortex

end

