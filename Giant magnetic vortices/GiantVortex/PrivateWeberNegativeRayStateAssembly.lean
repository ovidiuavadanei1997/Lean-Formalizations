module

public import GiantVortex.PrivateWeberNegativeRayClosedAssembly
public import GiantVortex.PrivateNegativeRayClassicalJets
import Mathlib.Tactic.NormNum

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateWeberNegativeRayStateAssembly

open PrivateWeberNegativeRayExtension PrivateNegativeRayClassicalJets
open PrivateWeberNegativeRayClosedAssembly

theorem weber_negative_ray_state_well_defined (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    (∃! V : C(Iio (0 : ℝ), ℝ × ℝ),
      (∀ x : Iio (0 : ℝ),
        HasDerivAt
          (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t)).1)
          (V x).2 (x : ℝ) ∧
        HasDerivAt
          (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t)).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (V x).1) (x : ℝ)) ∧
      Tendsto (fun x : Iio (0 : ℝ) => (V x).1 /
        (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ V : C(Iio (0 : ℝ), ℝ × ℝ),
      ((∀ x : Iio (0 : ℝ),
        HasDerivAt
          (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t)).1)
          (V x).2 (x : ℝ) ∧
        HasDerivAt
          (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t)).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (V x).1) (x : ℝ)) ∧
        Tendsto (fun x : Iio (0 : ℝ) => (V x).1 /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      ∀ x : Iio (0 : ℝ), (x : ℝ) ≤ -κ → 0 < (V x).1) := by
  rcases weber_negative_ray_closed_state_well_defined ν with
    ⟨⟨V, hV, hUnique⟩, hPositive⟩
  refine ⟨⟨V, ⟨interior_jets_of_closed_cut_jets (ν : ℝ) V hV.1, hV.2⟩, ?_⟩, ?_⟩
  · intro W hW
    exact hUnique W ⟨closed_cut_jets_of_interior_jets (ν : ℝ) W hW.1, hW.2⟩
  · intro W hW
    exact hPositive W ⟨closed_cut_jets_of_interior_jets (ν : ℝ) W hW.1, hW.2⟩

end GiantVortex.PrivateWeberNegativeRayStateAssembly

end
