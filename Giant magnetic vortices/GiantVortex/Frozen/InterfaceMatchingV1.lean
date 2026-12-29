module

import GiantVortex.Internal.InterfaceMatchingProviderV1
public import GiantVortex.Frozen.InterfaceTransferCharacterizationV1
public import GiantVortex.Frozen.InterfaceRightDataV1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- Proposition 3.9, jointly: endpoint uniqueness, common actual endpoint
families, rank three, a Euclidean lower bound uniform in the parameter for each
fixed cutoff, and rank at every matching point under the exact flow. -/
theorem interface_matching :
    let leftData : Set.Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β K => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧
        Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J → Set.OrdConnected J →
      (∀ β : J, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β.val U →
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β.val : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) →
        (Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0)) →
        (Tendsto U.1 atTop (𝓝 0) ∧ Tendsto U.2 atTop (𝓝 0)) →
        U = (0, 0)) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ cR : ℝ, 0 < cR ∧ ∃ CR : ℝ, 0 < CR ∧
        ∃ H G : (β : J) →
          {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β.val U},
          let ZH : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(H β).val.1 y, (H β).val.2 y,
              deriv (H β).val.1 y, deriv (H β).val.2 y]
          let ZG : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(G β).val.1 y, (G β).val.2 y,
              deriv (G β).val.1 y, deriv (G β).val.2 y]
          (∀ β : J, ∀ Y : ℝ, K₀ ≤ Y →
            LinearIndependent ℝ (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ)) ∧
            interfaceRightData β.val Y =
              (Submodule.span ℝ
                (Set.range (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ))) :
                  Set (Fin 4 → ℝ))) ∧
          (∀ Y : ℝ, K₀ ≤ Y →
            Continuous (fun β : J => ZH β Y) ∧
            Continuous (fun β : J => ZG β Y)) ∧
          (∀ β : J, ∀ y : ℝ, K₀ ≤ y →
            let a : ℝ := Real.sqrt (2 * (β.val : ℝ))
            let b : ℝ := Real.sqrt 2
            (‖ZH β y - Real.exp (-a * y) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ +
                ‖deriv (ZH β) y +
                  (a * Real.exp (-a * y)) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ ≤
              CR * Real.exp (-(a + cR) * y)) ∧
            (‖ZG β y - Real.exp (-b * y) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ +
                ‖deriv (ZG β) y +
                  (b * Real.exp (-b * y)) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ ≤
              CR * Real.exp (-(b + cR) * y))) ∧
          ∀ K : ℝ, K₀ ≤ K → ∃ ell : J → (Fin 4 → ℝ),
            Continuous ell ∧
            (∀ β : J, ell β 0 = 1 ∧ leftData β.val K =
              (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))) ∧
            let M : J → ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) := fun β t =>
              (ContinuousLinearMap.proj (0 : Fin 3)).smulRight
                  (interfaceTransfer β.val t (-K) (ell β)) -
                (ContinuousLinearMap.proj (1 : Fin 3)).smulRight (ZH β t) -
                (ContinuousLinearMap.proj (2 : Fin 3)).smulRight (ZG β t)
            (∀ β : J, Module.finrank ℝ (LinearMap.range (M β K).toLinearMap) = 3) ∧
            (∃ c : ℝ, 0 < c ∧ ∀ (β : J) (z : Fin 3 → ℝ),
              c * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 3))‖ ≤
                ‖(WithLp.toLp 2 (M β K z) : EuclideanSpace ℝ (Fin 4))‖) ∧
            ∀ (t : ℝ) (β : J),
              Module.finrank ℝ (LinearMap.range (M β t).toLinearMap) = 3 :=

by exact GiantVortex.Internal.interface_matching_v1

end GiantVortex

end

