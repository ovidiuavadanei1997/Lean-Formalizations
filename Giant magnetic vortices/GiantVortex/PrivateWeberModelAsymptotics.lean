module

public import GiantVortex.PrivateWeberRawQuantitativeBounds
public import GiantVortex.PrivateWeberModelCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Literal-nu quantitative model estimates on the actual closed tail.
Only the model equation and coefficient-one position normalization qualify
an arbitrary rival. Every numerical and Volterra premise is produced in
the proof. This does not treat the perturbed or physical Weber equation. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.PrivateWeberModelAsymptotics

open PrivateWeberVolterra PrivateWeberModelCutoff PrivateWeberStateBounds
open PrivateWeberRawQuantitativeBounds

theorem model_weber_raw_estimates (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let c : ℝ := a * (a - 1)
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |c|
    ∀ V : C(Iic (-κ), ℝ × ℝ),
      ((∀ x : Iic (-κ),
        HasDerivWithinAt
          (fun t : ℝ => (V ⟨min t (-κ), min_le_right t (-κ)⟩).1)
          (V x).2 (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (V ⟨min t (-κ), min_le_right t (-κ)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (V x).1) (Iic (-κ)) (x : ℝ)) ∧
        Tendsto
          (fun x : Iic (-κ) => (V x).1 /
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      ∀ x : Iic (-κ),
        (5 / 7 : ℝ) *
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) ≤ (V x).1 ∧
        0 < (V x).1 ∧
        |(V x).1 / (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1| ≤
          8 * |c| / (7 * (x : ℝ) ^ 2) ∧
        |(V x).2 / (V x).1 - (a / (x : ℝ) - (x : ℝ) / 2)| ≤
          18 * |c| / (5 * |(x : ℝ)| ^ 3) := by
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let c : ℝ := a * (a - 1)
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |c|
  have hnum := model_cutoff_estimates ν
  dsimp only at hnum ⊢
  rcases hnum with ⟨hκone, hκpos, hνκ, _hcκ, _hLpos, hLsmall, _hLlt,
    _hgap, htail, _hlower⟩
  have hsmall : |modelCoefficient (ν : ℝ)| / (2 * κ ^ 2) ≤ (1 / 8 : ℝ) := by
    simpa only [modelCoefficient] using hLsmall
  have htail' : (8 * |modelCoefficient (ν : ℝ)| / 7) / κ ^ 2 ≤ (2 / 7 : ℝ) := by
    simpa only [modelCoefficient] using htail
  intro V hV x
  have h := normalized_raw_state_quantitative_bounds ν.property hκone hνκ hsmall htail'
    V hV.1 hV.2 x
  have hxle : (x : ℝ) ≤ -κ := x.property
  have hxneg : (x : ℝ) < 0 := by linarith only [hxle, hκpos]
  simpa only [weight_eq_goal_normalizer (ν : ℝ) hxneg, modelCoefficient] using h

end GiantVortex.PrivateWeberModelAsymptotics

end
