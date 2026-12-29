module

public import GiantVortex.PrivateWeberNegativeRayStateAssembly
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.NormNum

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateWeberNegativeRayScalarAssembly

open PrivateWeberNegativeRayExtension PrivateWeberNegativeRayStateAssembly

theorem negative_ray_velocity_unique
    (D E F : C(Iio (0 : ℝ), ℝ))
    (hE : ∀ x : Iio (0 : ℝ),
      HasDerivAt
        (fun t : ℝ => D (negativeCut ((x : ℝ) / 2)
          (div_neg_of_neg_of_pos x.property (by norm_num)) t))
        (E x) (x : ℝ))
    (hF : ∀ x : Iio (0 : ℝ),
      HasDerivAt
        (fun t : ℝ => D (negativeCut ((x : ℝ) / 2)
          (div_neg_of_neg_of_pos x.property (by norm_num)) t))
        (F x) (x : ℝ)) : E = F := by
  apply ContinuousMap.ext
  intro x
  exact (hE x).unique (hF x)

theorem weber_negative_ray_scalar_well_defined (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    (∃! D : C(Iio (0 : ℝ), ℝ),
      (∃ E : C(Iio (0 : ℝ), ℝ), ∀ x : Iio (0 : ℝ),
        HasDerivAt
          (fun t : ℝ => D (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t))
          (E x) (x : ℝ) ∧
        HasDerivAt
          (fun t : ℝ => E (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t))
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) (x : ℝ)) ∧
      Tendsto (fun x : Iio (0 : ℝ) => D x /
        (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ D : C(Iio (0 : ℝ), ℝ),
      ((∃ E : C(Iio (0 : ℝ), ℝ), ∀ x : Iio (0 : ℝ),
        HasDerivAt
          (fun t : ℝ => D (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t))
          (E x) (x : ℝ) ∧
        HasDerivAt
          (fun t : ℝ => E (negativeCut ((x : ℝ) / 2)
            (div_neg_of_neg_of_pos x.property (by norm_num)) t))
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) (x : ℝ)) ∧
        Tendsto (fun x : Iio (0 : ℝ) => D x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : Iio (0 : ℝ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      ∀ x : Iio (0 : ℝ), (x : ℝ) ≤ -κ → 0 < D x) := by
  rcases weber_negative_ray_state_well_defined ν with
    ⟨⟨V, hV, hUnique⟩, hPositive⟩
  let D : C(Iio (0 : ℝ), ℝ) :=
    ⟨fun x => (V x).1, V.continuous.fst⟩
  let E : C(Iio (0 : ℝ), ℝ) :=
    ⟨fun x => (V x).2, V.continuous.snd⟩
  refine ⟨⟨D, ⟨⟨E, hV.1⟩, hV.2⟩, ?_⟩, ?_⟩
  · intro F hF
    rcases hF.1 with ⟨G, hFG⟩
    let W : C(Iio (0 : ℝ), ℝ × ℝ) :=
      ⟨fun x => (F x, G x), F.continuous.prodMk G.continuous⟩
    have hWV : W = V := hUnique W ⟨hFG, hF.2⟩
    apply ContinuousMap.ext
    intro x
    exact congrArg Prod.fst
      (congrArg (fun Z : C(Iio (0 : ℝ), ℝ × ℝ) => Z x) hWV)
  · intro F hF x hx
    rcases hF.1 with ⟨G, hFG⟩
    let W : C(Iio (0 : ℝ), ℝ × ℝ) :=
      ⟨fun x => (F x, G x), F.continuous.prodMk G.continuous⟩
    exact hPositive W ⟨hFG, hF.2⟩ x hx

end GiantVortex.PrivateWeberNegativeRayScalarAssembly

end
