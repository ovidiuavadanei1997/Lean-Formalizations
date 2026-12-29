module

public import GiantVortex.PrivateWeberRawReflection
public import GiantVortex.PrivateWeberStateBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! An ordinary internal assembly from concrete cutoff inequalities. Those
inequalities are produced at the exact model cutoff, not added to its goal. -/

public section

open Set Real Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateWeberConstructedState

open PrivateWeberVolterra PrivateWeberVolterraFixedPoint PrivateWeberModelKernel
open PrivateWeberAuxiliaryModelJet PrivateWeberRawReflection PrivateWeberStateBounds

/-- Produce a continuous normalized positive raw state from the actual
Volterra contraction. This internal lemma's numerical premises all have the
concrete producer `PrivateWeberModelCutoff.model_cutoff_estimates` at X=kappa.
It asserts no uniqueness and defines no physical mode. -/
theorem exists_positive_normalized_raw_state_of_cutoff_bounds {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (hsmall : |modelCoefficient ν| / (2 * X ^ 2) ≤ (1 / 8 : ℝ))
    (htail : (8 * |modelCoefficient ν| / 7) / X ^ 2 ≤ (2 / 7 : ℝ)) :
    ∃ U : ContinuousMap (Iic (-X)) (ℝ × ℝ),
      (∀ x : Iic (-X),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
          (U x).2 (Iic (-X)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
          (((x : ℝ) ^ 2 / 4 - ν / 2) * (U x).1) (Iic (-X)) (x : ℝ)) ∧
      Tendsto
        (fun x : Iic (-X) => (U x).1 /
          (Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
      ∀ x : Iic (-X), 0 < (U x).1 := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlt : |modelCoefficient ν| / (2 * X ^ 2) < 1 :=
    hsmall.trans_lt (by norm_num)
  obtain ⟨F, hF, _huniq⟩ := exists_unique_affineVolterra_fixedPoint hν hX hcut hlt
  obtain ⟨U, hform, hjets⟩ :=
    exists_raw_state_of_affineVolterra_fixedPoint hν hX hcut F hF
  have hformula : ∀ x : Iic (-X), (U x).1 = weight ν (x : ℝ) *
      (1 + F ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩ / (x : ℝ) ^ 2) := by
    intro x
    simpa only [auxiliaryJet_apply, neg_neg, neg_sq] using congrArg Prod.fst (hform x)
  have hnorm := norm_fixedPoint_le_eight_sevenths hν hX hcut hsmall F hF
  have hnormsmall : ‖F‖ / X ^ 2 ≤ (2 / 7 : ℝ) :=
    (div_le_div_of_nonneg_right hnorm (sq_nonneg X)).trans htail
  refine ⟨U, hjets, ?_, ?_⟩
  · have heq :
        (fun x : Iic (-X) => (U x).1 /
          (Real.rpow |(x : ℝ)| ((ν - 1) / 2) * Real.exp (-((x : ℝ) ^ 2) / 4))) =
        (fun x : Iic (-X) => (U x).1 / weight ν (x : ℝ)) := by
      funext x
      have hxle : (x : ℝ) ≤ -X := x.property
      have hx : (x : ℝ) < 0 := by linarith only [hxle, hXpos]
      rw [weight_eq_goal_normalizer ν hx]
    rw [heq]
    exact normalized_position_tendsto_one ν hXpos F U hformula
  · intro x
    exact (position_lower_bound_of_small_norm ν hXpos F U hformula hnormsmall x).2

end GiantVortex.PrivateWeberConstructedState

end
