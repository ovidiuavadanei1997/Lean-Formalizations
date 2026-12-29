module

public import GiantVortex.InterfaceWKBTails
public import GiantVortex.TerminalWKBSolutionOnRay
public import GiantVortex.VolterraQuadraticError
public import GiantVortex.FiniteWeberUniformBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative inverse-square normalization error for the actual limiting recessive construction. -/

public section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_limiting_solution_relative_error
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ β ∈ J, ∀ L : ℝ, L₀ ≤ L →
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let D := FiniteWeber.model p L (-1) 1
      ∃ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) ∧
        (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
          ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
            (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η) ∧
        Tendsto (fun η => d η / D η) atTop (𝓝 1) ∧
        (∀ η ∈ Ici L, |d η / D η - 1| ≤ C / η ^ 2) := by
  obtain ⟨C, hC, htail⟩ := exists_uniform_defect_tail J hJ
  obtain ⟨L₀, _hL₀pos, hL₀, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff 2 C hC.le
  refine ⟨C, hC, L₀, hL₀, ?_⟩
  intro β hβ L hL p D
  obtain ⟨d, hd, hode, ht, he⟩ := TerminalWKB.exists_normalized_solution_on_ray
    (limiting_momentum_properties β (hL₀.trans hL)).1
    (fun η hη => ((limiting_momentum_properties β (hL₀.trans hL)).2 η hη).1)
    (htail β hβ L (hL₀.trans hL)).1
    ((htail β hβ L (hL₀.trans hL)).2 L le_rfl).1
  refine ⟨d, hd, ?_, ht, ?_⟩
  · intro η hη
    exact calc
      derivWithin (derivWithin d (Ici L)) (Ici L) η =
          (p η ^ 2 + (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η :=
        (hode η hη).trans (by ring)
      _ = ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
          (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η :=
        congrArg (fun z : ℝ => (z + (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η)
          (sq_sqrt (momentum_bounds β.property.1 ((hL₀.trans hL).trans hη)
            (inward_gamma_linear_lower β η)).1.le)
  · intro η hη
    let E : ℝ → ℝ := fun t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
      (3 / 4 : ℝ) * derivWithin p (Ici L) t ^ 2 / p t ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) t / p t
    have hmass : (∫ s in Ici η, |E s| / p s) / 2 ≤ C / (4 * η ^ 2) :=
      (div_le_div_of_nonneg_right ((htail β hβ L (hL₀.trans hL)).2 η hη).2.2 zero_le_two).trans_eq
        (by ring)
    exact (show |d η / D η - 1| ≤ _ by simpa only [Real.norm_eq_abs] using he η hη).trans
      (TerminalWKB.mass_exp_le_of_quadratic_bound hC.le hmass (hsmall η (hL.trans hη)).2)

end GiantVortex.InterfaceWKB
end
