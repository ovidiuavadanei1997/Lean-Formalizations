module

public import GiantVortex.Frozen.WeberModelWellDefinedV1
public import GiantVortex.PrivateWeberModelBigO
public import GiantVortex.PrivateWeberModelCutoff
public import Mathlib.Topology.Constructions.SumProd

public section

open Set Filter Asymptotics
open scoped Topology

namespace GiantVortex

/-- Proposed scalar well-definedness and both model asymptotics on the actual
closed left tail. The velocity is existential typing for a classical scalar
solution; no rival is required to belong to a weighted ball. The ordinary
derivative of the min retraction agrees with the source derivative strictly
inside the tail, which is all the minus-infinity conclusion uses. -/
theorem weber_model_closed_tail_scalar_well_defined_asymptotics
    (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Iic (-κ)
    0 < κ ∧
    (∃! D : C(T, ℝ),
      (∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) T (x : ℝ)) ∧
      Tendsto
        (fun x : T => D x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ D : C(T, ℝ),
      ((∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) T (x : ℝ)) ∧
        Tendsto
          (fun x : T => D x /
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      (∀ x : T, 0 < D x) ∧
      ((fun x : T => D x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
        =O[comap (fun x : T => (x : ℝ)) atBot]
          (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
      ((fun x : T =>
          deriv (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩) (x : ℝ) /
            D x - (a / (x : ℝ) - (x : ℝ) / 2))
        =O[comap (fun x : T => (x : ℝ)) atBot]
          (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 3))) := by
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
  let T : Set ℝ := Iic (-κ)
  have hκ : 0 < κ :=
    (PrivateWeberModelCutoff.model_cutoff_estimates ν).2.1
  rcases weber_model_well_defined ν with ⟨⟨U, hU, hUnique⟩, hPositive⟩
  let D : C(T, ℝ) := ⟨fun x => (U x).1, U.continuous.fst⟩
  let E : C(T, ℝ) := ⟨fun x => (U x).2, U.continuous.snd⟩
  refine ⟨hκ, ?_, ?_⟩
  · refine ⟨D, ⟨⟨E, hU.1⟩, hU.2⟩, ?_⟩
    intro F hF
    rcases hF.1 with ⟨G, hFG⟩
    let W : C(T, ℝ × ℝ) :=
      ⟨fun x => (F x, G x), F.continuous.prodMk G.continuous⟩
    have hWU : W = U := hUnique W ⟨hFG, hF.2⟩
    apply ContinuousMap.ext
    intro x
    exact congrArg Prod.fst
      (congrArg (fun Z : C(T, ℝ × ℝ) => Z x) hWU)
  · intro F hF
    rcases hF.1 with ⟨G, hFG⟩
    let W : C(T, ℝ × ℝ) :=
      ⟨fun x => (F x, G x), F.continuous.prodMk G.continuous⟩
    have hBigO :=
      PrivateWeberModelAsymptotics.model_weber_raw_ordinary_deriv_bigO ν
        W ⟨hFG, hF.2⟩
    refine ⟨?_, hBigO.1, hBigO.2⟩
    intro x
    exact hPositive W ⟨hFG, hF.2⟩ x

end GiantVortex

end
