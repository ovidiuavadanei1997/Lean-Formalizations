module

public import GiantVortex.WeberActualRestrictions
public import GiantVortex.PrivateLiteralScalarCompanionState
import Mathlib.Tactic.Linarith

/-! Restrict the same actual state to a positive ray, retaining the original
state in the literal reduction-of-order integral. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivatePositiveRayCompanion

open WeberActualModelKernel

theorem exists_positive_companion {X : ℝ} (p : ℝ → ℝ)
    (U : C(Iic (-X), ℝ × ℝ))
    (hU : ∀ x : Iic (-X),
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
        (U x).2 (Iic (-X)) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
        (p x * (U x).1) (Iic (-X)) (x : ℝ))
    (hpos : ∀ᶠ t : ℝ in atBot,
      0 < (U ⟨min t (-X), min_le_right t (-X)⟩).1) :
    ∃ (Y : ℝ) (hXY : X ≤ Y),
      (∀ x : Iic (-Y), 0 < (restrictContinuous (neg_le_neg hXY) U x).1) ∧
      ∀ x0 : Iic (-Y), ∃ V : C(Iic (-Y), ℝ × ℝ),
        (∀ x : Iic (-Y),
          HasDerivWithinAt
            (fun t : ℝ => (V ⟨min t (-Y), min_le_right t (-Y)⟩).1)
            (V x).2 (Iic (-Y)) (x : ℝ) ∧
          HasDerivWithinAt
            (fun t : ℝ => (V ⟨min t (-Y), min_le_right t (-Y)⟩).2)
            (p x * (V x).1) (Iic (-Y)) (x : ℝ)) ∧
        (∀ x : Iic (-Y),
          (V x).1 = (restrictContinuous (neg_le_neg hXY) U x).1 *
            ∫ s : ℝ in (x0 : ℝ)..(x : ℝ),
              ((U ⟨min s (-X), min_le_right s (-X)⟩).1)⁻¹ ^ 2) ∧
        (∀ x : Iic (-Y),
          (restrictContinuous (neg_le_neg hXY) U x).1 * (V x).2 -
            (restrictContinuous (neg_le_neg hXY) U x).2 * (V x).1 = 1) ∧
        (∀ W : C(Iic (-Y), ℝ × ℝ),
          (∀ x : Iic (-Y),
            HasDerivWithinAt
              (fun t : ℝ => (W ⟨min t (-Y), min_le_right t (-Y)⟩).1)
              (W x).2 (Iic (-Y)) (x : ℝ) ∧
            HasDerivWithinAt
              (fun t : ℝ => (W ⟨min t (-Y), min_le_right t (-Y)⟩).2)
              (p x * (W x).1) (Iic (-Y)) (x : ℝ)) →
          ∃! ab : ℝ × ℝ,
            W = ab.1 • restrictContinuous (neg_le_neg hXY) U + ab.2 • V) := by
  obtain ⟨d, hd⟩ := eventually_atBot.mp hpos
  let Y := max X (-d)
  have hXY : X ≤ Y := le_max_left _ _
  have hbc : -Y ≤ -X := neg_le_neg hXY
  have hYd : -Y ≤ d := by
    have h := le_max_right X (-d)
    dsimp only [Y]
    linarith only [h]
  let UY := restrictContinuous hbc U
  have hUYpos : ∀ x : Iic (-Y), 0 < (UY x).1 := by
    intro x
    have hxX : (x : ℝ) ≤ -X := x.property.trans hbc
    have h := hd x (x.property.trans hYd)
    simpa only [UY, restrictContinuous_apply, min_eq_left hxX] using h
  let F : C(Iic (-X), ℝ) := ⟨fun x => (U x).1, continuous_fst.comp U.continuous⟩
  let G : C(Iic (-X), ℝ) := ⟨fun x => (U x).2, continuous_snd.comp U.continuous⟩
  have hUY : ∀ x : Iic (-Y),
      HasDerivWithinAt
        (fun t : ℝ => (UY ⟨min t (-Y), min_le_right t (-Y)⟩).1)
        (UY x).2 (Iic (-Y)) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (UY ⟨min t (-Y), min_le_right t (-Y)⟩).2)
        (p x * (UY x).1) (Iic (-Y)) (x : ℝ) := by
    intro x
    let z : Iic (-X) := ⟨(x : ℝ), x.property.trans hbc⟩
    constructor
    · change HasDerivWithinAt (clamp (restrictContinuous hbc F)) (G z)
        (Iic (-Y)) (x : ℝ)
      exact hasDerivWithinAt_clamp_restrict hbc F x.property (hU z).1
    · change HasDerivWithinAt (clamp (restrictContinuous hbc G)) (p x * F z)
        (Iic (-Y)) (x : ℝ)
      exact hasDerivWithinAt_clamp_restrict hbc G x.property (hU z).2
  refine ⟨Y, hXY, hUYpos, ?_⟩
  intro x0
  obtain ⟨V, hV, hfirst, _hsecond, hW, hbasis⟩ :=
    PrivateLiteralScalarCompanion.exists_literal_companion_state_basis p UY hUY hUYpos x0
  refine ⟨V, hV, ?_, hW, hbasis⟩
  intro x
  have hInt : (∫ s : ℝ in (x0 : ℝ)..(x : ℝ),
      ((UY ⟨min s (-Y), min_le_right s (-Y)⟩).1)⁻¹ ^ 2) =
      ∫ s : ℝ in (x0 : ℝ)..(x : ℝ),
        ((U ⟨min s (-X), min_le_right s (-X)⟩).1)⁻¹ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsY : s ≤ -Y := hs.2.trans (max_le x0.property x.property)
    have hsX : s ≤ -X := hsY.trans hbc
    simp only [UY, restrictContinuous_apply, min_eq_left hsY, min_eq_left hsX]
  rw [hfirst x, hInt]

end GiantVortex.PrivatePositiveRayCompanion

end
