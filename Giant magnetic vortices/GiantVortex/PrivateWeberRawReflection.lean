module

public import GiantVortex.PrivateWeberAuxiliaryModelJet
public import GiantVortex.PrivateWeberVolterraFixedPoint
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Set Real MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberRawReflection

open PrivateWeberVolterra PrivateWeberTailIntegrability
open PrivateWeberAuxiliaryModelJet PrivateWeberVolterraFixedPoint

/-- Reflect position and negate velocity. Its two first-jet premises have the
concrete producer `auxiliaryJet_*_hasDerivWithinAt`, used below. -/
theorem exists_reflected_state_of_right_jet (ν X : ℝ)
    (J : ContinuousMap (Ici X) (ℝ × ℝ))
    (hJp : ∀ x : Ici X, HasDerivWithinAt
      (fun y : ℝ => (J (rightRetraction X y)).1) (J x).2 (Ici X) (x : ℝ))
    (hJv : ∀ x : Ici X, HasDerivWithinAt
      (fun y : ℝ => (J (rightRetraction X y)).2)
      (((x : ℝ) ^ 2 / 4 - ν / 2) * (J x).1) (Ici X) (x : ℝ)) :
    ∃ U : ContinuousMap (Iic (-X)) (ℝ × ℝ),
      (∀ x : Iic (-X), U x =
        ((J ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩).1,
          -(J ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩).2)) ∧
      ∀ x : Iic (-X),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
          (U x).2 (Iic (-X)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
          (((x : ℝ) ^ 2 / 4 - ν / 2) * (U x).1) (Iic (-X)) (x : ℝ) := by
  have hmaps : MapsTo (fun t : ℝ => -t) (Iic (-X)) (Ici X) := by
    intro t ht
    have htle : t ≤ -X := ht
    change X ≤ -t
    simpa only [neg_neg] using neg_le_neg htle
  let flip : ContinuousMap (Iic (-X)) (Ici X) :=
    ⟨fun x => ⟨-(x : ℝ), hmaps x.property⟩,
      continuous_subtype_val.neg.subtype_mk (fun x => hmaps x.property)⟩
  let U : ContinuousMap (Iic (-X)) (ℝ × ℝ) :=
    ⟨fun x => ((J (flip x)).1, -(J (flip x)).2),
      (J.continuous.comp flip.continuous).fst.prodMk
        (J.continuous.comp flip.continuous).snd.neg⟩
  refine ⟨U, fun _ => rfl, ?_⟩
  intro x
  let r : Ici X := ⟨-(x : ℝ), hmaps x.property⟩
  have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1)
      (Iic (-X)) (x : ℝ) :=
    (hasDerivAt_id (x : ℝ)).neg.hasDerivWithinAt
  have hret (t : ℝ) (ht : t ∈ Iic (-X)) :
      (⟨-(min t (-X)), hmaps (min_le_right t (-X))⟩ : Ici X) =
        rightRetraction X (-t) := by
    apply Subtype.ext
    change -(min t (-X)) = max X (-t)
    rw [min_eq_left ht, max_eq_right (hmaps ht)]
  have heqp : ∀ t ∈ Iic (-X),
      (U ⟨min t (-X), min_le_right t (-X)⟩).1 =
        (J (rightRetraction X (-t))).1 := by
    intro t ht
    change (J ⟨-(min t (-X)), hmaps (min_le_right t (-X))⟩).1 =
      (J (rightRetraction X (-t))).1
    rw [hret t ht]
  have heqv : ∀ t ∈ Iic (-X),
      (U ⟨min t (-X), min_le_right t (-X)⟩).2 =
        -(J (rightRetraction X (-t))).2 := by
    intro t ht
    change -(J ⟨-(min t (-X)), hmaps (min_le_right t (-X))⟩).2 =
      -(J (rightRetraction X (-t))).2
    rw [hret t ht]
  have hUx : (U x).1 = (J r).1 := rfl
  have hUv : (U x).2 = -(J r).2 := rfl
  have hr : (r : ℝ) = -(x : ℝ) := rfl
  constructor
  · have hd : HasDerivWithinAt
        (fun t : ℝ => (J (rightRetraction X (-t))).1)
        ((J r).2 * (-1)) (Iic (-X)) (x : ℝ) :=
      (hJp r).comp (x : ℝ) hneg hmaps
    have hc : HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
        ((J r).2 * (-1)) (Iic (-X)) (x : ℝ) :=
      hd.congr_of_mem heqp x.property
    have hvalue : (J r).2 * (-1) = (U x).2 := by
      rw [hUv]
      ring
    exact hc.congr_deriv hvalue
  · have hd0 : HasDerivWithinAt
        (fun t : ℝ => (J (rightRetraction X (-t))).2)
        ((((r : ℝ) ^ 2 / 4 - ν / 2) * (J r).1) * (-1))
        (Iic (-X)) (x : ℝ) :=
      (hJv r).comp (x : ℝ) hneg hmaps
    have hd : HasDerivWithinAt
        (fun t : ℝ => -(J (rightRetraction X (-t))).2)
        (-((((r : ℝ) ^ 2 / 4 - ν / 2) * (J r).1) * (-1)))
        (Iic (-X)) (x : ℝ) :=
      hd0.neg
    have hc : HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
        (-((((r : ℝ) ^ 2 / 4 - ν / 2) * (J r).1) * (-1)))
        (Iic (-X)) (x : ℝ) :=
      hd.congr_of_mem heqv x.property
    have hvalue : -((((r : ℝ) ^ 2 / 4 - ν / 2) * (J r).1) * (-1)) =
        (((x : ℝ) ^ 2 / 4 - ν / 2) * (U x).1) := by
      rw [hUx, hr]
      ring
    exact hc.congr_deriv hvalue

/-- The actual Volterra identity produces both required within jets; those
jets are not assumptions of this ordinary reconstruction lemma. -/
theorem exists_raw_state_of_affineVolterra_fixedPoint {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (hF : F = affineVolterra hν hX hcut F) :
    ∃ U : ContinuousMap (Iic (-X)) (ℝ × ℝ),
      (∀ x : Iic (-X), U x =
        ((auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F
          ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩).1,
         -(auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F
          ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg (show (x : ℝ) ≤ -X from x.property)⟩).2)) ∧
      ∀ x : Iic (-X),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
          (U x).2 (Iic (-X)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
          (((x : ℝ) ^ 2 / 4 - ν / 2) * (U x).1) (Iic (-X)) (x : ℝ) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have heq : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s := by
    intro x
    simpa only [tailFactor, mul_div_assoc] using
      (congrArg (fun G : Ici X →ᵇ ℝ => G x) hF).trans
        (affineVolterra_apply hν hX hcut F x)
  let J : ContinuousMap (Ici X) (ℝ × ℝ) :=
    ⟨auxiliaryJet ν hXpos F, auxiliaryJet_continuous ν hXpos F⟩
  exact exists_reflected_state_of_right_jet ν X J
    (auxiliaryJet_position_hasDerivWithinAt hν hX hcut F heq)
    (auxiliaryJet_velocity_hasDerivWithinAt hν hX hcut F heq)

end GiantVortex.PrivateWeberRawReflection

end
