module

public import GiantVortex.PrivateWeberAuxiliaryAsymptotics
public import GiantVortex.PrivateWeberRawReflection
public import GiantVortex.PrivateWeberRawUniqueness
public import GiantVortex.PrivateWeberStateBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quantitative transfer from a produced Volterra witness to EVERY raw
normalized model state. No rival positivity, fixed-point equation, bounded
correction, Gaussian estimate or logarithmic-derivative estimate is assumed.
The numerical cutoff premises are discharged at the literal cutoff next. -/

public section

open Real Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateWeberRawQuantitativeBounds

open PrivateWeberVolterra PrivateWeberModelKernel PrivateWeberVolterraFixedPoint
open PrivateWeberRawReflection PrivateWeberAuxiliaryModelJet PrivateWeberStateBounds
open PrivateWeberRawUniqueness PrivateWeberAuxiliaryAsymptotics

theorem normalized_raw_state_quantitative_bounds {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (hsmall : |modelCoefficient ν| / (2 * X ^ 2) ≤ (1 / 8 : ℝ))
    (htail : (8 * |modelCoefficient ν| / 7) / X ^ 2 ≤ (2 / 7 : ℝ))
    (V : C(Iic (-X), ℝ × ℝ))
    (hV : ∀ x : Iic (-X),
      HasDerivWithinAt
        (fun t : ℝ => (V ⟨min t (-X), min_le_right t (-X)⟩).1)
        (V x).2 (Iic (-X)) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (V ⟨min t (-X), min_le_right t (-X)⟩).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) * (V x).1) (Iic (-X)) (x : ℝ))
    (hVnorm : Tendsto
      (fun x : Iic (-X) => (V x).1 /
        (Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4)))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) :
    ∀ x : Iic (-X),
      (5 / 7 : ℝ) * weight ν (x : ℝ) ≤ (V x).1 ∧ 0 < (V x).1 ∧
      |(V x).1 / weight ν (x : ℝ) - 1| ≤
        8 * |modelCoefficient ν| / (7 * (x : ℝ) ^ 2) ∧
      |(V x).2 / (V x).1 - (((ν - 1) / 2) / (x : ℝ) - (x : ℝ) / 2)| ≤
        18 * |modelCoefficient ν| / (5 * |(x : ℝ)| ^ 3) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  obtain ⟨F, hF, _⟩ := exists_unique_affineVolterra_fixedPoint hν hX hcut
    (hsmall.trans_lt (by norm_num))
  obtain ⟨U, hform, hU⟩ := exists_raw_state_of_affineVolterra_fixedPoint hν hX hcut F hF
  have hposition : ∀ x : Iic (-X), (U x).1 = weight ν (x : ℝ) *
      (1 + F ⟨-(x : ℝ), by
        change X ≤ -(x : ℝ)
        simpa only [neg_neg] using
          neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2) := by
    intro x
    simpa only [auxiliaryJet_apply, neg_neg, neg_sq] using congrArg Prod.fst (hform x)
  have hUnorm0 := normalized_position_tendsto_one ν hXpos F U hposition
  have hUnorm : Tendsto
      (fun x : Iic (-X) => (U x).1 /
        (Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4)))
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
    have heq : (fun x : Iic (-X) => (U x).1 /
        (Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4))) =
        (fun x : Iic (-X) => (U x).1 / weight ν (x : ℝ)) := by
      funext x
      have hxle : (x : ℝ) ≤ -X := x.property
      have hxneg : (x : ℝ) < 0 := by linarith only [hxle, hXpos]
      rw [weight_eq_goal_normalizer ν hxneg]
    rw [heq]
    exact hUnorm0
  have hVU := normalized_raw_states_eq ν hXpos V U hV hU hVnorm hUnorm
  have hnorm := norm_fixedPoint_le_eight_sevenths hν hX hcut hsmall F hF
  have hnormsmall : ‖F‖ / X ^ 2 ≤ (2 / 7 : ℝ) :=
    (div_le_div_of_nonneg_right hnorm (sq_nonneg X)).trans htail
  intro x
  rw [hVU]
  let r : Ici X := ⟨-(x : ℝ), by
    change X ≤ -(x : ℝ)
    simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩
  have hr : (r : ℝ) = -(x : ℝ) := rfl
  have hxle : (x : ℝ) ≤ -X := x.property
  have hxneg : (x : ℝ) < 0 := by linarith only [hxle, hXpos]
  have hrabs : (r : ℝ) = |(x : ℝ)| := by rw [abs_of_neg hxneg]
  have hrsq : (r : ℝ) ^ 2 = (x : ℝ) ^ 2 := by rw [hr, neg_sq]
  have hweight : weight ν (-(r : ℝ)) = weight ν (x : ℝ) := by rw [hr, neg_neg]
  have hUp : (U x).1 = (auxiliaryJet ν hXpos F r).1 := by
    simpa only [r, Prod.fst] using congrArg Prod.fst (hform x)
  have hUv : (U x).2 = -(auxiliaryJet ν hXpos F r).2 := by
    simpa only [r, Prod.snd] using congrArg Prod.snd (hform x)
  have haux := auxiliaryJet_relative_log_bounds hX hcut F hnorm hnormsmall r
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hUp, hweight] using haux.1
  · simpa only [hUp] using haux.2.1
  · simpa only [hUp, hweight, hrsq] using haux.2.2.1
  · have hsign : (-(auxiliaryJet ν hXpos F r).2) /
        (auxiliaryJet ν hXpos F r).1 -
          (((ν - 1) / 2) / (x : ℝ) - (x : ℝ) / 2) =
        -((auxiliaryJet ν hXpos F r).2 / (auxiliaryJet ν hXpos F r).1 -
          (((ν - 1) / 2) / (r : ℝ) - (r : ℝ) / 2)) := by
      rw [neg_div, hr]
      simp only [div_neg, neg_div]
      ring
    rw [hUv, hUp, hsign, abs_neg]
    simpa only [hrabs] using haux.2.2.2

end GiantVortex.PrivateWeberRawQuantitativeBounds

end
