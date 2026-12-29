module

import GiantVortex.Internal.InterfaceBPSKernelProviderV1
public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- The normalized canonical interface at beta one has no nonzero classical
Jacobi field in the source's right-decaying, left-recessive endpoint class. -/
theorem interface_bps_kernel
    (β : Set.Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1)
    (V : (ℝ → ℝ) × (ℝ → ℝ))
    (hV : InterfaceJacobiSolution β V)
    (hleft : ∃ A : ℝ,
      Tendsto (fun y : ℝ => V.1 y / Real.exp (-(y ^ 2) / 2))
        atBot (𝓝 A))
    (hnormalized :
      Tendsto V.2 atBot (𝓝 0) ∧
      Tendsto (deriv V.2) atBot (𝓝 0))
    (hright :
      Tendsto V.1 atTop (𝓝 0) ∧
      Tendsto V.2 atTop (𝓝 0)) :
    V = (0, 0) :=

by exact GiantVortex.Internal.interface_bps_kernel_v1 β hβ V hV hleft hnormalized hright

end GiantVortex

end

