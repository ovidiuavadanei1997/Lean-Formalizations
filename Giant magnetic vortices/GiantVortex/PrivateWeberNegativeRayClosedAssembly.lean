module

public import GiantVortex.Frozen.WeberModelWellDefinedV1
public import GiantVortex.PrivateNegativeRayRestriction
public import GiantVortex.PrivateWeberNegativeRayUniqueness
public import GiantVortex.PrivateNegativeRayTailLimit
import Mathlib.Tactic.Positivity

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateWeberNegativeRayClosedAssembly

open PrivateWeberNegativeRayExtension PrivateWeberNegativeRayUniqueness
open PrivateNegativeRayRestriction PrivateNegativeRayTailLimit

theorem weber_negative_ray_closed_state_well_defined (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    (∃! V : C(Iio (0 : ℝ), ℝ × ℝ),
      (∀ (b : ℝ) (hb : b < 0) (x : Iic b),
        HasDerivWithinAt
          (fun t : ℝ => (V (negativeCut b hb t)).1)
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
          (Iic b) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (V (negativeCut b hb t)).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) *
            (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
          (Iic b) (x : ℝ)) ∧
      Tendsto (fun x : Iio (0 : ℝ) => (V x).1 /
        (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ V : C(Iio (0 : ℝ), ℝ × ℝ),
      ((∀ (b : ℝ) (hb : b < 0) (x : Iic b),
        HasDerivWithinAt
          (fun t : ℝ => (V (negativeCut b hb t)).1)
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
          (Iic b) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (V (negativeCut b hb t)).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) *
            (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
          (Iic b) (x : ℝ)) ∧
        Tendsto (fun x : Iio (0 : ℝ) => (V x).1 /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      ∀ x : Iio (0 : ℝ), (x : ℝ) ≤ -κ → 0 < (V x).1) := by
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
  have hκ : 0 < κ := by
    dsimp only [κ]
    positivity
  have hc : -κ < 0 := neg_lt_zero.mpr hκ
  rcases GiantVortex.weber_model_well_defined ν with
    ⟨⟨U, hU, hUniqueTail⟩, hPositiveTail⟩
  obtain ⟨V, hagrees, hV⟩ :=
    exists_negative_ray_extension (ν : ℝ) (-κ) hc U hU.1
  have hVnorm := normalized_limit_of_tail_agreement (-κ) hc U V hagrees
    (fun t : ℝ => Real.rpow |t| a * Real.exp (-(t ^ 2) / 4)) (1 : ℝ) hU.2
  refine ⟨⟨V, ⟨hV, hVnorm⟩, ?_⟩, ?_⟩
  · intro W hW
    let R : C(Iic (-κ), ℝ × ℝ) := negativeRayTailRestriction (-κ) hc W
    have hR := closed_tail_jets_of_negative_ray_jets (ν : ℝ) (-κ) hc W hW.1
    have hRnorm := normalized_tail_limit_of_negative_ray_limit (-κ) hc W
      (fun t : ℝ => Real.rpow |t| a * Real.exp (-(t ^ 2) / 4)) (1 : ℝ) hW.2
    have hRU : R = U := hUniqueTail R ⟨hR, hRnorm⟩
    apply negative_ray_eq_of_tail_eq (ν : ℝ) (-κ) hc W V hW.1 hV
    intro x
    have hvalue := congrArg (fun F : C(Iic (-κ), ℝ × ℝ) => F x) hRU
    change W ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ -κ from x.property) hc⟩ = U x at hvalue
    exact hvalue.trans (hagrees x).symm
  · intro W hW x hx
    let R : C(Iic (-κ), ℝ × ℝ) := negativeRayTailRestriction (-κ) hc W
    have hR := closed_tail_jets_of_negative_ray_jets (ν : ℝ) (-κ) hc W hW.1
    have hRnorm := normalized_tail_limit_of_negative_ray_limit (-κ) hc W
      (fun t : ℝ => Real.rpow |t| a * Real.exp (-(t ^ 2) / 4)) (1 : ℝ) hW.2
    exact hPositiveTail R ⟨hR, hRnorm⟩ ⟨(x : ℝ), hx⟩

end GiantVortex.PrivateWeberNegativeRayClosedAssembly

end
