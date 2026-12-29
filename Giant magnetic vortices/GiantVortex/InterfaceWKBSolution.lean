module

public import GiantVortex.InterfaceWKBTails
public import GiantVortex.TerminalWKBSolutionOnRay
public import GiantVortex.TerminalWKBSmallMass
import GiantVortex.FiniteWeberUniformBounds
import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive, WKB-normalized solution of the actual limiting equation,
with a common compact-parameter cutoff and no input analytic estimates. -/

public section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_positive_limiting_solution (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ β ∈ J, ∀ L : ℝ, L₀ ≤ L →
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let D := FiniteWeber.model p L (-1) 1
      ∃ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) ∧
        (∀ η ∈ Ici L, 0 < d η) ∧
        (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
          ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
            (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η) ∧
        Tendsto (fun η => d η / D η) atTop (𝓝 1) ∧
        (∀ η ∈ Ici L, D η / 2 ≤ d η ∧ d η ≤ 3 * D η / 2) := by
  obtain ⟨C, hC, htail⟩ := exists_uniform_defect_tail J hJ
  obtain ⟨L₀, _, hL₀, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff 2 C hC.le
  refine ⟨L₀, hL₀, fun β hβ L hL => ?_⟩
  obtain ⟨d, hd, hode, ht, he⟩ := TerminalWKB.exists_normalized_solution_on_ray
    (limiting_momentum_properties β (hL₀.trans hL)).1
    (fun η hη => ((limiting_momentum_properties β (hL₀.trans hL)).2 η hη).1)
    (htail β hβ L (hL₀.trans hL)).1
    ((htail β hβ L (hL₀.trans hL)).2 L le_rfl).1
  have hcone : ∀ η ∈ Ici L,
      FiniteWeber.model (fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))) L (-1) 1 η / 2 ≤ d η ∧
      d η ≤ 3 * FiniteWeber.model (fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))) L (-1) 1 η / 2 := by
    exact fun η hη =>
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let E := fun t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
        (3 / 4 : ℝ) * (derivWithin p (Ici L) t) ^ 2 / p t ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) t / p t
      let hmass : (∫ s in Ici η, |E s| / p s) / 2 ≤ 1 / 4 := calc
        (∫ s in Ici η, |E s| / p s) / 2 ≤ (C / (2 * η ^ 2)) / 2 :=
          div_le_div_of_nonneg_right ((htail β hβ L (hL₀.trans hL)).2 η hη).2.2 zero_le_two
        _ = (C / η ^ 2) / 4 := by ring
        _ ≤ (1 / 4 : ℝ) / 4 := div_le_div_of_nonneg_right
          (hsmall η (hL.trans hη)).2 (by norm_num)
        _ ≤ 1 / 4 := by norm_num
      TerminalWKB.value_bounds_of_small_mass
        (FiniteWeberModelKernel.model_pos zero_lt_one
          ((limiting_momentum_properties β (hL₀.trans hL)).2 η hη).1) hmass (he η hη)
  exact ⟨d, hd,
    fun η hη => (div_pos (FiniteWeberModelKernel.model_pos
      (p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ)))
      (a := L) (σ := -1) (x := η) zero_lt_one
      ((limiting_momentum_properties β (hL₀.trans hL)).2 η hη).1) zero_lt_two).trans_le (hcone η hη).1,
    fun η hη => calc
      derivWithin (derivWithin d (Ici L)) (Ici L) η =
          (sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ)) ^ 2 +
            (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η := (hode η hη).trans (by ring)
      _ = ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
            (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η :=
        congrArg (fun z : ℝ => (z + (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η)
          (sq_sqrt (momentum_bounds β.property.1 ((hL₀.trans hL).trans hη)
            (inward_gamma_linear_lower β η)).1.le),
    ht, hcone⟩

end GiantVortex.InterfaceWKB
end
