module

public import GiantVortex.TerminalWKBNormalizedRepresentation
public import GiantVortex.TerminalWKBRayData

/-! Volterra representation of the normalized branch from physical ray data.
Only the coefficients inside the integrals are extended to the left. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB

theorem exists_correction_of_normalized_solution_on_ray {p E d : ℝ → ℝ} {L : ℝ}
    (hp2 : ContDiffOn ℝ 2 p (Ici L)) (hp0 : ∀ x ∈ Ici L, 0 < p x)
    (hE : ContinuousOn E (Ici L))
    (hi : IntegrableOn (fun x => |E x| / p x) (Ici L))
    (hd : ContDiffOn ℝ 2 d (Ici L)) (hdpos : ∀ x ∈ Ici L, 0 < d x)
    (hdODE : ∀ x ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) x =
      (p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) x / p x + E x) * d x)
    (hDzero : Tendsto (model p L (-1) 1) atTop (𝓝 0))
    (hdnorm : Tendsto (fun x => d x / model p L (-1) 1 x) atTop (𝓝 1)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ContDiffOn ℝ 2 f (Ici L) ∧
      (∀ x ∈ Ici L, d x = model p L (-1) 1 x * f x) ∧
      (∀ x ∈ Ici L, f x = 1 + rayValue (rightExtension L p) (rightExtension L E) f L x) ∧
      (∀ x ∈ Ici L, derivWithin f (Ici L) x =
        raySlope (rightExtension L p) (rightExtension L E) f L x) ∧
      (∀ x ∈ Ici L, ‖f x - 1‖ ≤ ((∫ s in Ici x, |E s| / p s) / 2) *
        exp ((∫ s in Ici x, |E s| / p s) / 2)) ∧
      (∀ x, ‖f x‖ ≤ exp ((∫ s in Ici L, |E s| / p s) / 2)) := by
  have hmodel : ∀ᶠ x in atTop, model (rightExtension L p) L (-1) 1 x = model p L (-1) 1 x :=
    (eventually_ge_atTop L).mono (fun _ hx => model_rightExtension p hx (-1) 1)
  have hzero : Tendsto (model (rightExtension L p) L (-1) 1) atTop (𝓝 0) :=
    hDzero.congr' (hmodel.mono (fun _ hx => hx.symm))
  have hnorm : Tendsto (fun x => d x / model (rightExtension L p) L (-1) 1 x) atTop (𝓝 1) :=
    hdnorm.congr' (hmodel.mono (fun x hx => congrArg (fun z : ℝ => d x / z) hx.symm))
  have hode : ∀ x ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) x =
      ((rightExtension L p x) ^ 2 +
        (3 / 4 : ℝ) * (derivWithin (rightExtension L p) (Ici L) x) ^ 2 / (rightExtension L p x) ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin (rightExtension L p) (Ici L)) (Ici L) x /
          rightExtension L p x + rightExtension L E x) * d x := by
    intro x hx
    simpa only [rightExtension_eq p hx, rightExtension_eq E hx,
      derivWithin_rightExtension p hx, second_derivWithin_rightExtension p hx] using hdODE x hx
  obtain ⟨f, hf, hf2, hdF, hfix, hderiv, he, hb⟩ :=
    exists_correction_of_normalized_solution (continuous_rightExtension hp2.continuousOn)
      (rightExtension_pos hp0) (continuous_rightExtension hE)
      (integrableOn_reflectedDensity_rightExtension (integrableOn_reflectedDensity hi))
      (contDiffOn_rightExtension hp2) hd hdpos hode hzero hnorm
  refine ⟨f, hf, hf2, (fun x hx => ?_), hfix, hderiv, (fun x hx => ?_), ?_⟩
  · simpa only [model_rightExtension p hx (-1) 1] using hdF x hx
  · simpa only [cumulativeMass_rightExtension p E (neg_le_neg hx),
      cumulativeMass_eq_half_tail] using he x hx
  · simpa only [cumulativeMass_rightExtension p E (le_refl (-L)),
      cumulativeMass_eq_half_tail] using hb

end GiantVortex.TerminalWKB
end
