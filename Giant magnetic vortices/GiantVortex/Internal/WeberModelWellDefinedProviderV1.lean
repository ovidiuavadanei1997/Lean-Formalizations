module

public import GiantVortex.PrivateWeberModelCutoff
public import GiantVortex.PrivateWeberConstructedState
public import GiantVortex.PrivateWeberRawUniqueness

public section

open Filter
open scoped Topology

namespace GiantVortex.Internal

open PrivateWeberVolterra PrivateWeberModelCutoff
open PrivateWeberConstructedState PrivateWeberRawUniqueness

/-- Exact joint model well-definedness goal, proved below its public anchor. -/
theorem weber_model_well_defined_v1 (ν : Set.Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Set.Iic (-κ)
    (∃! U : ContinuousMap T (ℝ × ℝ),
      (∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).1)
          (U x).2 T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (U x).1) T (x : ℝ)) ∧
      Tendsto
        (fun x : T => (U x).1 /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (Filter.comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ U : ContinuousMap T (ℝ × ℝ),
      ((∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).1)
          (U x).2 T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (U x).1) T (x : ℝ)) ∧
        Tendsto
          (fun x : T => (U x).1 /
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (Filter.comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      ∀ x : T, 0 < (U x).1) :=
by
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
  have hcut := model_cutoff_estimates ν
  dsimp only at hcut
  rcases hcut with ⟨hκone, hκpos, hνκ, _hb, _hLambdaNonneg, hLambdaLe, _hLambdaLt,
    _hgap, htail, _hpositive⟩
  have hsmall : |modelCoefficient (ν : ℝ)| / (2 * κ ^ 2) ≤ (1 / 8 : ℝ) := by
    simpa only [modelCoefficient] using hLambdaLe
  have htail' : (8 * |modelCoefficient (ν : ℝ)| / 7) / κ ^ 2 ≤ (2 / 7 : ℝ) := by
    simpa only [modelCoefficient] using htail
  obtain ⟨U, hUode, hUnorm, hUpos⟩ :=
    exists_positive_normalized_raw_state_of_cutoff_bounds
      (ν := (ν : ℝ)) (X := κ) ν.property hκone hνκ hsmall htail'
  refine ⟨?_, ?_⟩
  · refine ⟨U, ⟨hUode, hUnorm⟩, ?_⟩
    intro V hV
    exact normalized_raw_states_eq (ν : ℝ) (X := κ) hκpos V U
      hV.1 hUode hV.2 hUnorm
  · intro V hV x
    have hVU := normalized_raw_states_eq (ν : ℝ) (X := κ) hκpos V U
      hV.1 hUode hV.2 hUnorm
    rw [hVU]
    exact hUpos x

end GiantVortex.Internal

end
