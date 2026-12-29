module

public import GiantVortex.GaussianMagneticHalfLineBound
public import GiantVortex.HalfLineWeightedJetConstruction
public import GiantVortex.HalfLineGaussianWeightPositivity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full magnetic Green response belongs to the manuscript's weighted C¹ space. -/

public section
open Set MeasureTheory
namespace GiantVortex.GaussianHalfLine

theorem exists_magnetic_green_jet {c p K A : ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici K))
    (hbound : ∀ s ∈ Ici K,
      |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) :
    ∃ z : HalfLineC1.Jet K (HalfLineGaussian.weight (by linarith only [hK]) c p)
        (HalfLineGaussian.derivativeWeight (by linarith only [hK]) c p),
      (∀ x : Ici K,
        HalfLineC1.value z x = ∫ s in Ici (x : ℝ), (s - (x : ℝ)) * F s ∧
        HalfLineC1.velocity z x = -(∫ s in Ici (x : ℝ), F s)) ∧
      ‖z‖ ≤ ((8 / c ^ 2 + 2 / c) / K) * A := by
  have hi := forcing_integrable_and_first_moment hc hK hp hF hbound
  obtain ⟨z, hz, hn⟩ := HalfLineC1.exists_jet_of_bounds
    (HalfLineGaussian.weight_pos (by linarith only [hK]) c p)
    (HalfLineGaussian.derivativeWeight_pos (by linarith only [hK]) c p)
    (show 0 ≤ (8 / c ^ 2 / K) * A by positivity)
    (show 0 ≤ (2 / c / K) * A by positivity)
    (fun _ hx => MagneticHalfLine.green_hasDerivWithinAt hF hi.1 hi.2 hx)
    (fun _ hx => (MagneticHalfLine.greenJet_hasDerivWithinAt hF hi.1 hx).continuousWithinAt)
    (fun x => (magnetic_green_weighted_bounds hc hK hp hA hF hbound x x.property).1)
    (fun x => (magnetic_green_weighted_bounds hc hK hp hA hF hbound x x.property).2)
  exact ⟨z, hz, hn.trans_eq (by ring)⟩

end GiantVortex.GaussianHalfLine
end
