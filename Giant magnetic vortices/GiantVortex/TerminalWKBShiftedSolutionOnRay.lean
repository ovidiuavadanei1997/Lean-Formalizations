module

public import GiantVortex.TerminalWKBShiftedSolution
public import GiantVortex.TerminalWKBRayData

/-! The reconstructed solution solves the literal equation on the original ray.
The auxiliary constant extensions disappear from the equation and normalization. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB

theorem shiftedSolution_properties_on_ray {p E : ℝ → ℝ} {L : ℝ}
    (hp2 : ContDiffOn ℝ 2 p (Ici L)) (hp0 : ∀ η ∈ Ici L, 0 < p η)
    (hE : ContinuousOn E (Ici L))
    (hi : IntegrableOn (fun η => |E η| / p η) (Ici L)) (v : Ici L →ᵇ ℝ)
    (hv : ∀ y : Ici L, v y = 1 + ∫ t : ℝ in Ici 0,
      shiftedKernel (rightExtension L p) (rightExtension L E) L y (projIci 0 t) *
        v (projIci L (L + t))) :
    let d := shiftedSolution (rightExtension L p) L v
    let D := model p L (-1) 1
    ContDiffOn ℝ 2 d (Ici L) ∧
      (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
        (p η ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 -
          (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η + E η) * d η) ∧
      Tendsto (fun η => d η / D η) atTop (𝓝 1) ∧
      (∀ η ∈ Ici L, ‖d η / D η - 1‖ ≤
        ((∫ s in Ici η, |E s| / p s) / 2) * exp ((∫ s in Ici η, |E s| / p s) / 2)) := by
  obtain ⟨hd, hode, ht, he⟩ := shiftedSolution_properties
    (continuous_rightExtension hp2.continuousOn) (rightExtension_pos hp0)
    (continuous_rightExtension hE) L
    (integrableOn_reflectedDensity_rightExtension (integrableOn_reflectedDensity hi))
    (contDiffOn_rightExtension hp2) v hv
  exact ⟨hd,
    (fun η hη => by
      simpa only [rightExtension_eq p hη, rightExtension_eq E hη,
        derivWithin_rightExtension p hη, second_derivWithin_rightExtension p hη] using hode η hη),
    ht.congr' ((eventually_ge_atTop L).mono fun η hη =>
      congrArg (fun z : ℝ => shiftedSolution (rightExtension L p) L v η / z)
        (model_rightExtension p hη (-1) 1)),
    (fun η hη => by
      simpa only [model_rightExtension p hη (-1) 1,
        cumulativeMass_rightExtension p E (neg_le_neg hη), cumulativeMass_eq_half_tail] using he η hη)⟩

end GiantVortex.TerminalWKB
end
