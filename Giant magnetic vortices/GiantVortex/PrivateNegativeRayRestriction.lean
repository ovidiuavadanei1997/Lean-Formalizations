module

public import GiantVortex.PrivateWeberNegativeRayExtension
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions

/-! Literal restriction of an actual negative-ray state to a closed tail.
The subtype inclusion is cofinal for the actual value-comap atBot filters.
No state is selected and no physical mode is defined. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateNegativeRayRestriction

open PrivateWeberNegativeRayExtension

@[expose] def negativeRayTailRestriction (c : ℝ) (hc : c < 0)
    (V : C(Iio (0 : ℝ), ℝ × ℝ)) : C(Iic c, ℝ × ℝ) :=
  ⟨fun x => V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ c from x.property) hc⟩,
    V.continuous.comp ((continuous_subtype_val : Continuous (fun x : Iic c => (x : ℝ))).subtype_mk (p := Iio (0 : ℝ))
      (fun x : Iic c => lt_of_le_of_lt (show (x : ℝ) ≤ c from x.property) hc))⟩

theorem negative_ray_tail_inclusion_tendsto (c : ℝ) (hc : c < 0) :
    Tendsto (fun x : Iic c =>
      (⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ c from x.property) hc⟩ : Iio (0 : ℝ)))
      (comap (fun x : Iic c => (x : ℝ)) (atBot : Filter ℝ))
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) (atBot : Filter ℝ)) := by
  apply tendsto_comap_iff.mpr
  exact (tendsto_comap : Tendsto (fun x : Iic c => (x : ℝ))
    (comap (fun x : Iic c => (x : ℝ)) (atBot : Filter ℝ)) atBot)

theorem normalized_tail_limit_of_negative_ray_limit (c : ℝ) (hc : c < 0)
    (V : C(Iio (0 : ℝ), ℝ × ℝ)) (m : ℝ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun x : Iio (0 : ℝ) => (V x).1 / m (x : ℝ))
      (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 L)) :
    Tendsto (fun x : Iic c => (negativeRayTailRestriction c hc V x).1 / m (x : ℝ))
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 L) := by
  exact hlim.comp (negative_ray_tail_inclusion_tendsto c hc)

theorem closed_tail_jets_of_negative_ray_jets (ν c : ℝ) (hc : c < 0)
    (V : C(Iio (0 : ℝ), ℝ × ℝ))
    (hV : ∀ (b : ℝ) (hb : b < 0) (x : Iic b),
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).1)
        (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
        (Iic b) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) *
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
        (Iic b) (x : ℝ)) :
    ∀ x : Iic c,
      HasDerivWithinAt
        (fun t : ℝ => (negativeRayTailRestriction c hc V
          ⟨min t c, min_le_right t c⟩).1)
        (negativeRayTailRestriction c hc V x).2 (Iic c) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (negativeRayTailRestriction c hc V
          ⟨min t c, min_le_right t c⟩).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) *
          (negativeRayTailRestriction c hc V x).1) (Iic c) (x : ℝ) := by
  intro x
  exact hV c hc x

end GiantVortex.PrivateNegativeRayRestriction

end
