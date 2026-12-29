module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import GiantVortex.Internal.InterfaceProviderV1
public import GiantVortex.Frozen.InterfaceSolutionV1

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- Full joint statement of thm:interface, not a proof and not a
conditional statement with CHMO as an extra hypothesis. -/
theorem interface_exists_unique (β : ℝ) (hβ₀ : 0 < β) (hβ₄ : β < 4) :
    ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution ⟨β, hβ₀, hβ₄⟩ U ∧
      (∀ V : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution ⟨β, hβ₀, hβ₄⟩ V → V = U) ∧
      (∀ y : ℝ,
        0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧
        0 < U.2 y ∧ -Real.sqrt β < deriv U.2 y ∧ deriv U.2 y < 0 ∧
        0 < deriv (deriv U.2) y) ∧
      (∀ y : ℝ,
        (deriv U.1 y) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 y) ^ 2 =
          U.2 y ^ 2 * U.1 y ^ 2 + (β / 2) * (1 - U.1 y ^ 2) ^ 2) :=

by exact GiantVortex.Internal.interface_exists_unique_v1

end GiantVortex

end

