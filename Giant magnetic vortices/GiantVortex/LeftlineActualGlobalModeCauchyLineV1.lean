module

public import GiantVortex.LeftlineRawLeftAdmissibilityScalingV1
public import GiantVortex.LeftlineCauchyLineAlgebraV1
import Mathlib.Tactic.FinCases

/-! Exact literal raw Cauchy data from an actual admissible global mode and
PROVED completeness. Every admissible competitor, including zero, occurs. -/

public section

open Filter
open scoped Topology

namespace GiantVortex.LeftlineActualGlobalModeCauchyLineV1

/-- Ordinary exact-set assembly. Its mode-admissibility and completeness
inputs must be produced by the source construction and raw recovery; this
conditional algebra theorem is not a source certification claim. -/
theorem actual_raw_data_eq_normalized_mode_span
    (β : Set.Ioo (0 : ℝ) 4) (Y : ℝ) (M : ℝ → ℝ)
    (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : InterfaceJacobiSolution β U)
    (A : ℝ) (hNorm : Tendsto (fun y => U.1 y / M y) atBot (𝓝 A))
    (hPsi : Tendsto U.2 atBot (𝓝 0))
    (hPsip : Tendsto (deriv U.2) atBot (𝓝 0))
    (hNonzero : U.1 (-Y) ≠ 0)
    (hComplete : ∀ V : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceJacobiSolution β V →
      (∃ B : ℝ, Tendsto (fun y => V.1 y / M y) atBot (𝓝 B)) →
      Tendsto V.2 atBot (𝓝 0) → Tendsto (deriv V.2) atBot (𝓝 0) →
      ∃ a : ℝ,
        (![V.1 (-Y), V.2 (-Y), deriv V.1 (-Y), deriv V.2 (-Y)] : Fin 4 → ℝ) =
          a • (![U.1 (-Y), U.2 (-Y), deriv U.1 (-Y), deriv U.2 (-Y)] : Fin 4 → ℝ)) :
    let leftData : Set (Fin 4 → ℝ) := {z | ∃ V : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceJacobiSolution β V ∧
      (∃ B : ℝ, Tendsto (fun y => V.1 y / M y) atBot (𝓝 B)) ∧
      Tendsto V.2 atBot (𝓝 0) ∧ Tendsto (deriv V.2) atBot (𝓝 0) ∧
      z = ![V.1 (-Y), V.2 (-Y), deriv V.1 (-Y), deriv V.2 (-Y)]}
    let ell : Fin 4 → ℝ := ![1, U.2 (-Y) / U.1 (-Y),
      deriv U.1 (-Y) / U.1 (-Y), deriv U.2 (-Y) / U.1 (-Y)]
    ell 0 = 1 ∧
      leftData = (Submodule.span ℝ ({ell} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) ∧
      Module.finrank ℝ (Submodule.span ℝ ({ell} : Set (Fin 4 → ℝ))) = 1 := by
  let leftData : Set (Fin 4 → ℝ) := {z | ∃ V : (ℝ → ℝ) × (ℝ → ℝ),
    InterfaceJacobiSolution β V ∧
    (∃ B : ℝ, Tendsto (fun y => V.1 y / M y) atBot (𝓝 B)) ∧
    Tendsto V.2 atBot (𝓝 0) ∧ Tendsto (deriv V.2) atBot (𝓝 0) ∧
    z = ![V.1 (-Y), V.2 (-Y), deriv V.1 (-Y), deriv V.2 (-Y)]}
  let v : Fin 4 → ℝ := ![U.1 (-Y), U.2 (-Y), deriv U.1 (-Y), deriv U.2 (-Y)]
  have hInto (a : ℝ) : a • v ∈ leftData := by
    have hs := LeftlineRawLeftAdmissibilityScalingV1.actual_left_admissibility_smul
      hU M A a hNorm hPsi hPsip
    exact ⟨a • U, hs.1, ⟨a * A, hs.2.1⟩, hs.2.2.1, hs.2.2.2.1,
      (hs.2.2.2.2 (-Y)).symm⟩
  have hOnto (z : Fin 4 → ℝ) (hz : z ∈ leftData) : ∃ a : ℝ, z = a • v := by
    obtain ⟨V, hV, hVN, hVP, hVPP, rfl⟩ := hz
    exact hComplete V hV hVN hVP hVPP
  have hSpan := LeftlineCauchyLineAlgebraV1.eq_span_of_scalar_orbit leftData v hInto hOnto
  have hv : v 0 ≠ 0 := hNonzero
  have hNormed := LeftlineCauchyLineAlgebraV1.normalized_state_span_and_finrank v hv
  have hEll : (![1, U.2 (-Y) / U.1 (-Y), deriv U.1 (-Y) / U.1 (-Y),
      deriv U.2 (-Y) / U.1 (-Y)] : Fin 4 → ℝ) = fun i => v i / v 0 := by
    ext i
    fin_cases i
    · exact (div_self hNonzero).symm
    · rfl
    · rfl
    · rfl
  change _ ∧ leftData = _ ∧ _
  rw [hEll]
  exact ⟨hNormed.1, hSpan.trans (congrArg (fun S : Submodule ℝ (Fin 4 → ℝ) =>
    (S : Set (Fin 4 → ℝ))) hNormed.2.1.symm), hNormed.2.2⟩

end GiantVortex.LeftlineActualGlobalModeCauchyLineV1

end
