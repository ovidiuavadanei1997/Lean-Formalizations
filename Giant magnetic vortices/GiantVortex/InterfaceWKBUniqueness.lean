module

public import GiantVortex.InterfaceWKBSolution
public import GiantVortex.InterfaceWKBModelDecay
public import GiantVortex.NormalizedScalarRayUniqueness

/-! The actual limiting branch, with unrestricted uniqueness among normalized
C² solutions of the manuscript's exact scalar equation. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_unique_limiting_solution (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ β ∈ J, ∀ L : ℝ, L₀ ≤ L →
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let D := FiniteWeber.model p L (-1) 1
      let Q := fun t => (interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ) +
        (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2
      ∃ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) ∧
        (∀ η ∈ Ici L, 0 < d η) ∧
        (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η = Q η * d η) ∧
        Tendsto (fun η => d η / D η) atTop (𝓝 1) ∧
        (∀ η ∈ Ici L, D η / 2 ≤ d η ∧ d η ≤ 3 * D η / 2) ∧
        (∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ici L) →
          (∀ η ∈ Ici L, derivWithin (derivWithin u (Ici L)) (Ici L) η = Q η * u η) →
          Tendsto (fun η => u η / D η) atTop (𝓝 1) → EqOn u d (Ici L)) := by
  obtain ⟨L₀, hL₀, hex⟩ := exists_uniform_positive_limiting_solution J hJ
  refine ⟨L₀, hL₀, fun β hβ L hL => ?_⟩
  obtain ⟨d, hd, hpos, hode, hnorm, hcone⟩ := hex β hβ L hL
  exact ⟨d, hd, hpos, hode, hnorm, hcone, fun u hu huode hunorm =>
    NormalizedScalarRayUniqueness.eqOn_of_same_normalization hu hd huode hode hpos
      (fun η hη => (limiting_model_pos β (hL₀.trans hL) hη).ne')
      (limiting_model_tendsto_zero β (hL₀.trans hL)) hunorm hnorm⟩

end GiantVortex.InterfaceWKB
end
