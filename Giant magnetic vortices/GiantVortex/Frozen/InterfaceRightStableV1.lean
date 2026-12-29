module

import GiantVortex.Internal.InterfaceRightStableProviderV1
public import GiantVortex.Frozen.InterfaceRightDataV1
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section

namespace GiantVortex

/-- On a compact parameter interval, one common tail cutoff and positive
error rate admit a continuous choice of two actual global Jacobi modes.
Their Cauchy vectors span exactly all raw right-decaying data. Uniform
leading errors include the derivative of the entire four-state vector. -/
theorem interface_right_stable :
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J → Set.OrdConnected J →
      ∃ Y₁ : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∃ H G : (β : J) →
          {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β.val U},
          let ZH : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(H β).val.1 y, (H β).val.2 y,
              deriv (H β).val.1 y, deriv (H β).val.2 y]
          let ZG : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(G β).val.1 y, (G β).val.2 y,
              deriv (G β).val.1 y, deriv (G β).val.2 y]
          (∀ β : J, ∀ Y : ℝ, Y₁ ≤ Y →
            LinearIndependent ℝ (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ)) ∧
            interfaceRightData β.val Y =
              (Submodule.span ℝ
                (Set.range (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ))) :
                  Set (Fin 4 → ℝ)) ∧
            Module.finrank ℝ
              (Submodule.span ℝ
                (Set.range (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ)))) = 2) ∧
          (∀ Y : ℝ, Y₁ ≤ Y →
            Continuous (fun β : J => ZH β Y) ∧
            Continuous (fun β : J => ZG β Y)) ∧
          (∀ β : J, ∀ y : ℝ, Y₁ ≤ y →
            let a : ℝ := Real.sqrt (2 * (β.val : ℝ))
            let b : ℝ := Real.sqrt 2
            (‖ZH β y - Real.exp (-a * y) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ +
                ‖deriv (ZH β) y +
                  (a * Real.exp (-a * y)) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ ≤
              C * Real.exp (-(a + c) * y)) ∧
            (‖ZG β y - Real.exp (-b * y) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ +
                ‖deriv (ZG β) y +
                  (b * Real.exp (-b * y)) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ ≤
              C * Real.exp (-(b + c) * y))) :=

by exact GiantVortex.Internal.interface_right_stable_v1

end GiantVortex

end

