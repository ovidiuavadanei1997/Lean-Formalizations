module

public import GiantVortex.LeftScalarGraphConvergence

/-! The arbitrary-family form of uniform left scalar graph convergence, including every-degree membership. -/

public section
open Set MeasureTheory
namespace GiantVortex.LeftScalarGraph

theorem scalar_graph_convergence_of_minimizer_family
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) {L : ℝ} (hL : 1 ≤ L) :
    ∀ (N : ℕ) (hN : 2 ≤ N)
      (U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ))
      (hU : ∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n))
      (hmin : ∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
        radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
    let R : J → Ici N → ℝ := fun β n =>
      radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
    let F : J → Ici N → ℝ → ℝ := fun β n η =>
      if η < R β n then (U β n).1 (R β n - η) else 0
    let F₂ : J → Ici N → ℝ → ℝ := fun β n η =>
      if η < R β n then deriv (deriv (U β n).1) (R β n - η) else 0
    let V : J → Ici N → ℝ → ℝ := fun β n η =>
      (1 + η ^ 2) * (F β n η - (interfaceOrbit β.1).1 (-η))
    let V₂ : J → Ici N → ℝ → ℝ := fun β n η =>
      F₂ β n η - deriv (deriv (interfaceOrbit β.1).1) (-η)
    (∀ (β : J) (n : Ici N),
      MemLp (V β n) 2 (volume.restrict (Ioi L)) ∧
      MemLp (V₂ β n) 2 (volume.restrict (Ioi L))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
      (eLpNorm (V β n) 2 (volume.restrict (Ioi L))).toReal +
        (eLpNorm (V₂ β n) 2 (volume.restrict (Ioi L))).toReal < ε) := by
  intro N hN U hU hmin R F F₂ V V₂
  refine ⟨fun β n => difference_tail_memLp_of_minimum J hJ β
    (hN.trans n.property) (hU β n) (hmin β n) hL, ?_⟩
  intro ε hε
  obtain ⟨N₁, _hN₁, hsmall⟩ := exists_uniform_difference_tail_norm_small J hJ hL ε hε
  exact ⟨N₁, fun β n hn => (hsmall β n hn (U β n) (hU β n) (hmin β n)).2.2⟩

end GiantVortex.LeftScalarGraph
end
