module

public import GiantVortex.TerminalWKBSolution
public import GiantVortex.TerminalWKBRayData

/-! Infinite WKB construction from coefficients on the physical ray alone.
The coefficient extensions preserve the actual ray derivatives and model. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB

theorem exists_normalized_solution_on_ray {p E : ℝ → ℝ} {L : ℝ}
    (hp2 : ContDiffOn ℝ 2 p (Ici L)) (hp0 : ∀ η ∈ Ici L, 0 < p η)
    (hE : ContinuousOn E (Ici L))
    (hi : IntegrableOn (fun η => |E η| / p η) (Ici L)) :
    let D := model p L (-1) 1
    ∃ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) ∧
      (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
        (p η ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 -
          (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η + E η) * d η) ∧
      Tendsto (fun η => d η / D η) atTop (𝓝 1) ∧
      (∀ η ∈ Ici L, ‖d η / D η - 1‖ ≤
        ((∫ s in Ici η, |E s| / p s) / 2) * exp ((∫ s in Ici η, |E s| / p s) / 2)) := by
  obtain ⟨d, hd, hode, ht, he⟩ := exists_normalized_solution
    (continuous_rightExtension hp2.continuousOn) (rightExtension_pos hp0)
    (continuous_rightExtension hE) L
    (integrableOn_reflectedDensity_rightExtension (integrableOn_reflectedDensity hi))
    (contDiffOn_rightExtension hp2)
  exact ⟨d, hd,
    (fun η hη => by
      simpa only [rightExtension_eq p hη, rightExtension_eq E hη,
        derivWithin_rightExtension p hη, second_derivWithin_rightExtension p hη] using hode η hη),
    ht.congr' ((eventually_ge_atTop L).mono fun η hη =>
      congrArg (fun z : ℝ => d η / z) (model_rightExtension p hη (-1) 1)),
    (fun η hη => by
      simpa only [model_rightExtension p hη (-1) 1,
        cumulativeMass_rightExtension p E (neg_le_neg hη), cumulativeMass_eq_half_tail] using he η hη)⟩

end GiantVortex.TerminalWKB
end
