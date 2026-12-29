module

public import GiantVortex.InterfaceWKBDefectContinuity
public import GiantVortex.InterfaceWKBDefect
public import GiantVortex.TerminalWKBRayParameterExtension
public import GiantVortex.TerminalWKBContinuousCorrections
import GiantVortex.FiniteWeberUniformBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A continuous Volterra correction family for the actual limiting interface
coefficients, with all estimates and the common cutoff produced. -/

public section
open Set Real MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_continuous_corrections (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      let p : J → ℝ → ℝ := fun β t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let E : J → ℝ → ℝ := fun β t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
        (3 / 4 : ℝ) * (derivWithin (p β) (Ici L) t) ^ 2 / p β t ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin (p β) (Ici L)) (Ici L) t / p β t
      let pe := fun β => TerminalWKB.rightExtension L (p β)
      let Ee := fun β => TerminalWKB.rightExtension L (E β)
      ∃ v : J → (Ici L →ᵇ ℝ), Continuous v ∧ ∀ (β : J) (y : Ici L),
        v β y = 1 + ∫ t : ℝ in Ici 0,
          TerminalWKB.shiftedKernel (pe β) (Ee β) L y (projIci 0 t) *
            v β (projIci L (L + t)) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_defect_bound J hJ
  obtain ⟨L₀, _, hL₀, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff 2 C hC.le
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  exact
    let p : J → ℝ → ℝ := fun β t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
    let E : J → ℝ → ℝ := fun β t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
      (3 / 4 : ℝ) * (derivWithin (p β) (Ici L) t) ^ 2 / p β t ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin (p β) (Ici L)) (Ici L) t / p β t
    let hL₂ := hL₀.trans hL
    TerminalWKB.exists_continuous_shifted_corrections
      (fun β => TerminalWKB.rightExtension L (p β))
      (fun β => TerminalWKB.rightExtension L (E β))
      (TerminalWKB.continuous_rightExtension_family p (limiting_symbols_joint_continuous J hJ hL₂).1)
      (fun β x => TerminalWKB.rightExtension_pos
        (fun η hη => ((limiting_momentum_properties β hL₂).2 η hη).1) x)
      (TerminalWKB.continuous_rightExtension_family E (limiting_defect_joint_continuous J hJ hL₂))
      (zero_lt_two.trans_le hL₂) hC.le
      (fun β s hs => by
        simpa only [TerminalWKB.rightExtension_eq (E β) hs, TerminalWKB.rightExtension_eq (p β) hs] using
          (show |E β s| / p β s ≤ C / s ^ 3 from (hb β β.property L hL₂).2 s hs))
      (calc
        C / (4 * L ^ 2) = (C / L ^ 2) / 4 := by ring
        _ ≤ (1 / 4 : ℝ) / 4 := div_le_div_of_nonneg_right (hsmall L hL).2 (by norm_num)
        _ ≤ 1 / 2 := by norm_num)

end GiantVortex.InterfaceWKB
end
