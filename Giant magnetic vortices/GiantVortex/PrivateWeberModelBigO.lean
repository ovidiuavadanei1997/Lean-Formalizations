module

public import GiantVortex.PrivateWeberModelAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Ring

/-! The two source model Big-O conclusions with their actual minus-infinity
pullback filter. The constants are explicit functions of nu, and both
orders are obtained from the quantitative theorem, not assumed. -/

public section

open Real Set Filter Asymptotics
open scoped Topology

namespace GiantVortex.PrivateWeberModelAsymptotics

theorem model_weber_raw_bigO (ν : Ioi (0 : ℝ)) :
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
      ((fun x : Iic (-κ) => (V x).1 /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
        =O[comap (fun x : Iic (-κ) => (x : ℝ)) atBot]
          (fun x : Iic (-κ) => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
      ((fun x : Iic (-κ) => (V x).2 / (V x).1 -
          (a / (x : ℝ) - (x : ℝ) / 2))
        =O[comap (fun x : Iic (-κ) => (x : ℝ)) atBot]
          (fun x : Iic (-κ) => (1 : ℝ) / |(x : ℝ)| ^ 3)) := by
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let c : ℝ := a * (a - 1)
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |c|
  dsimp only
  intro V hV
  have h := model_weber_raw_estimates ν V hV
  constructor
  · apply IsBigO.of_bound (8 * |c| / 7)
    apply Eventually.of_forall
    intro x
    have hscale : (8 * |c| / 7) * |(1 : ℝ) / |(x : ℝ)| ^ 2| =
        8 * |c| / (7 * (x : ℝ) ^ 2) := by
      rw [abs_div, abs_one, abs_pow, abs_abs, sq_abs]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hscale]
    exact (h x).2.2.1
  · apply IsBigO.of_bound (18 * |c| / 5)
    apply Eventually.of_forall
    intro x
    have hscale : (18 * |c| / 5) * |(1 : ℝ) / |(x : ℝ)| ^ 3| =
        18 * |c| / (5 * |(x : ℝ)| ^ 3) := by
      rw [abs_div, abs_one, abs_pow, abs_abs]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hscale]
    exact (h x).2.2.2

theorem model_weber_raw_ordinary_deriv_bigO (ν : Ioi (0 : ℝ)) :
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
      ((fun x : Iic (-κ) => (V x).1 /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
        =O[comap (fun x : Iic (-κ) => (x : ℝ)) atBot]
          (fun x : Iic (-κ) => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
      ((fun x : Iic (-κ) =>
          deriv (fun t : ℝ => (V ⟨min t (-κ), min_le_right t (-κ)⟩).1) (x : ℝ) /
            (V x).1 - (a / (x : ℝ) - (x : ℝ) / 2))
        =O[comap (fun x : Iic (-κ) => (x : ℝ)) atBot]
          (fun x : Iic (-κ) => (1 : ℝ) / |(x : ℝ)| ^ 3)) := by
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let c : ℝ := a * (a - 1)
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |c|
  dsimp only
  intro V hV
  have h := model_weber_raw_estimates ν V hV
  refine ⟨(model_weber_raw_bigO ν V hV).1, ?_⟩
  apply IsBigO.of_bound (18 * |c| / 5)
  have hlate : ∀ᶠ x : Iic (-κ) in
      comap (fun x : Iic (-κ) => (x : ℝ)) atBot, (x : ℝ) < -κ :=
    (tendsto_comap : Tendsto (fun x : Iic (-κ) => (x : ℝ))
      (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) atBot).eventually
        (eventually_lt_atBot (-κ))
  filter_upwards [hlate] with x hx
  have hd : deriv (fun t : ℝ => (V ⟨min t (-κ), min_le_right t (-κ)⟩).1)
      (x : ℝ) = (V x).2 :=
    ((hV.1 x).1.hasDerivAt (Iic_mem_nhds hx)).deriv
  have hscale : (18 * |c| / 5) * |(1 : ℝ) / |(x : ℝ)| ^ 3| =
      18 * |c| / (5 * |(x : ℝ)| ^ 3) := by
    rw [abs_div, abs_one, abs_pow, abs_abs]
    ring
  rw [hd, Real.norm_eq_abs, Real.norm_eq_abs, hscale]
  exact (h x).2.2.2

end GiantVortex.PrivateWeberModelAsymptotics

end
