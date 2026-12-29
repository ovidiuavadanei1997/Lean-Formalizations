module

public import GiantVortex.InterfaceRightStableJointAssembly
import Mathlib.Tactic.FinCases

public section

open Set Filter
open scoped Topology BigOperators

namespace GiantVortex.Internal

open InterfaceRightStableJointAssembly InterfaceJostGlobalExtension
open InterfaceJostGlobalModeFacts InterfaceSpectralRates

/-- Exact implementation of the public joint right-stable statement,
projected from the same genuinely proved full joint family. -/
theorem interface_right_stable_v1 :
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
              C * Real.exp (-(b + c) * y))) := by
  intro J hJ _hOrd
  have hClosure : IsCompact (closure J) := by
    simpa only [hJ.isClosed.closure_eq] using hJ
  obtain ⟨S, c, C, _hS, hc, hC, U, _hChannels, _hRaw, hLI, _hMem,
    hSpan, _hJoint, hC0, hError, _hGlobal, _hZero, _hDelta,
    _hRayFrame, _hRay, _hRayZero, _hRayDelta, _hLater⟩ :=
      exists_joint_right_stable_family J hClosure
  have hState (β : J) (j : Fin 2) : cauchyState (β : Ioo (0 : ℝ) 4) (U j β) =
      fun y => ![(U j β).val.1 y, (U j β).val.2 y,
        deriv (U j β).val.1 y, deriv (U j β).val.2 y] := by
    funext y
    exact cauchyState_apply _ _ y
  refine ⟨S, c, hc, C, hC, U 0, U 1, ?_, ?_, ?_⟩
  · intro β Y hY
    have hModes :
        (![cauchyState (β : Ioo (0 : ℝ) 4) (U 0 β) Y,
           cauchyState (β : Ioo (0 : ℝ) 4) (U 1 β) Y] : Fin 2 → Fin 4 → ℝ) =
          fun j => cauchyState (β : Ioo (0 : ℝ) 4) (U j β) Y := by
      funext j
      fin_cases j <;> rfl
    change LinearIndependent ℝ
        (![cauchyState _ (U 0 β) Y, cauchyState _ (U 1 β) Y] : Fin 2 → Fin 4 → ℝ) ∧
      interfaceRightData (β : Ioo (0 : ℝ) 4) Y =
        (Submodule.span ℝ (Set.range
          (![cauchyState _ (U 0 β) Y, cauchyState _ (U 1 β) Y] : Fin 2 → Fin 4 → ℝ)) :
            Set (Fin 4 → ℝ)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range
        (![cauchyState _ (U 0 β) Y, cauchyState _ (U 1 β) Y] : Fin 2 → Fin 4 → ℝ))) = 2
    rw [hModes]
    exact ⟨hLI β Y, (hSpan β Y hY).1, (hSpan β Y hY).2⟩
  · intro Y hY
    exact ⟨hC0 Y hY 0, hC0 Y hY 1⟩
  · intro β y hy
    have hH := hError β 0 y hy
    have hG := hError β 1 y hy
    rw [hState β 0] at hH
    rw [hState β 1] at hG
    constructor
    · simpa only [cauchyState, (leadingState_apply (β : Ioo (0 : ℝ) 4)).1,
        (mass_apply (β : Ioo (0 : ℝ) 4)).1] using hH
    · simpa only [cauchyState, (leadingState_apply (β : Ioo (0 : ℝ) 4)).2,
        (mass_apply (β : Ioo (0 : ℝ) 4)).2] using hG

end GiantVortex.Internal

end
