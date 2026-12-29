module

public import GiantVortex.InterfaceWKBRelativeError
public import GiantVortex.InterfaceWKBUniqueness

/-! The quantitative WKB error holds for every actually normalized limiting recessive solution. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_normalized_solution_error
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ β ∈ J, ∀ L : ℝ, L₀ ≤ L →
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let D := FiniteWeber.model p L (-1) 1
      ∀ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) →
        (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
          ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
            (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η) →
        Tendsto (fun η => d η / D η) atTop (𝓝 1) →
        ∀ η ∈ Ici L, |d η / D η - 1| ≤ C / η ^ 2 := by
  obtain ⟨C, hC, L₁, hL₁, hex⟩ := exists_uniform_limiting_solution_relative_error J hJ
  obtain ⟨L₂, _hL₂, huniq⟩ := exists_uniform_unique_limiting_solution J hJ
  refine ⟨C, hC, max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro β hβ L hL p D d hd hode hnorm η hη
  obtain ⟨v, hv, hvode, hvnorm, hverr⟩ := hex β hβ L ((le_max_left _ _).trans hL)
  obtain ⟨u, _hu, _hupos, _huode, _hunorm, _hucone, huunique⟩ :=
    huniq β hβ L ((le_max_right _ _).trans hL)
  exact (congrArg (fun x : ℝ => |x / D η - 1|)
    ((huunique d hd hode hnorm hη).trans (huunique v hv hvode hvnorm hη).symm)).trans_le
      (hverr η hη)

end GiantVortex.InterfaceWKB
end
