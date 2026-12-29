module

public import GiantVortex.PrivateWeberTailFTC
public import GiantVortex.PrivateWeberModelCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A literal auxiliary closed-ray jet for an arbitrary supplied F.
This is not a choice or definition of the manuscript's physical Weber mode.
The elementary model-calculus dependency is itself still unelaborated. -/

public section

open Real Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberAuxiliaryModelJet

open PrivateWeberVolterra PrivateWeberModelKernel PrivateWeberKernelContinuity
open PrivateWeberTailIntegrability PrivateWeberTailFTC PrivateWeberModelCalculus

theorem positiveDensity_hasDerivAt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (positiveDensity ν)
      (-2 * (((ν - 1) / 2) / x - x / 2) * positiveDensity ν x) x := by
  have hm := reflected_weight_pos ν hx
  have hd := ((reflected_weight_hasDerivAt ν hx).pow 2).inv (pow_ne_zero 2 hm.ne')
  convert hd using 1
  · funext y
    simp only [positiveDensity, inverseSquare, Pi.inv_apply, Pi.pow_apply]
  · simp only [positiveDensity, inverseSquare, Pi.pow_apply]
    field_simp [hm.ne']
    ring

theorem correctionSlope_hasDerivWithinAt (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) {x : ℝ} (hx : X ≤ x) :
    HasDerivWithinAt (correctionSlope ν X F)
      (-2 * (((ν - 1) / 2) / x - x / 2) * correctionSlope ν X F x -
        modelCoefficient ν * tailFactor X F x) (Ici X) x := by
  have hxpos : 0 < x := hX.trans_le hx
  have hm := reflected_weight_pos ν hxpos
  have hd := (((positiveDensity_hasDerivAt ν hxpos).hasDerivWithinAt (s := Ici X)).mul
    (tailB_hasDerivWithinAt ν hX F hx)).const_mul (modelCoefficient ν)
  convert hd using 1
  · funext y
    simp only [correctionSlope, Pi.mul_apply, mul_assoc]
  · dsimp only [correctionSlope, bIntegrand, positiveDensity, inverseSquare]
    field_simp [hm.ne']
    ring

@[expose] noncomputable def auxiliaryJet (ν : ℝ) {X : ℝ} (_hX : 0 < X)
    (F : Ici X →ᵇ ℝ) (x : Ici X) : ℝ × ℝ :=
  (weight ν (-(x : ℝ)) * (1 + correction X F (x : ℝ)),
   weight ν (-(x : ℝ)) * (((ν - 1) / 2) / (x : ℝ) - (x : ℝ) / 2) *
       (1 + correction X F (x : ℝ)) +
     weight ν (-(x : ℝ)) * correctionSlope ν X F (x : ℝ))

theorem auxiliaryJet_apply (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    auxiliaryJet ν hX F x =
      (weight ν (-(x : ℝ)) * (1 + F x / (x : ℝ) ^ 2),
       weight ν (-(x : ℝ)) * (((ν - 1) / 2) / (x : ℝ) - (x : ℝ) / 2) *
           (1 + F x / (x : ℝ) ^ 2) +
         weight ν (-(x : ℝ)) *
           (modelCoefficient ν * positiveDensity ν (x : ℝ) * tailB ν X F (x : ℝ))) := by
  simp only [auxiliaryJet, correction, correctionSlope,
    extendRight_apply_of_le X F (x : ℝ) x.property]

theorem auxiliaryJet_on_ray (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) {y : ℝ} (hy : X ≤ y) :
    auxiliaryJet ν hX F (rightRetraction X y) =
      (weight ν (-y) * (1 + correction X F y),
       weight ν (-y) * (((ν - 1) / 2) / y - y / 2) * (1 + correction X F y) +
         weight ν (-y) * correctionSlope ν X F y) := by
  have hr : rightRetraction X y = ⟨y, hy⟩ := Subtype.ext (max_eq_right hy)
  rw [hr]
  rfl

theorem auxiliaryJet_continuous (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) : Continuous (auxiliaryJet ν hX F) := by
  have hW := weight_continuous_ray ν hX
  have hu : Continuous (fun x : Ici X => correction X F (x : ℝ)) :=
    ((extendRight X F).continuous.comp continuous_subtype_val).div
      (continuous_subtype_val.pow 2) (fun x => pow_ne_zero 2 (hX.trans_le x.property).ne')
  have hL : Continuous (fun x : Ici X => ((ν - 1) / 2) / (x : ℝ) - (x : ℝ) / 2) :=
    (continuous_const.div continuous_subtype_val (fun x => (hX.trans_le x.property).ne')).sub
      (continuous_subtype_val.div_const 2)
  have hρ : Continuous (fun x : Ici X => positiveDensity ν (x : ℝ)) :=
    ((positiveDensity_continuousOn ν).mono (fun x hx => hX.trans_le hx)).domRestrict
  have hS : Continuous (fun x : Ici X => correctionSlope ν X F (x : ℝ)) :=
    (continuous_const.mul hρ).mul (tailB_continuous_ray ν hX F)
  exact (hW.mul (continuous_const.add hu)).prodMk
    (((hW.mul hL).mul (continuous_const.add hu)).add (hW.mul hS))

theorem auxiliaryJet_position_hasDerivWithinAt {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    (x : Ici X) :
    HasDerivWithinAt
      (fun y : ℝ => (auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F
        (rightRetraction X y)).1)
      (auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F x).2 (Ici X) (x : ℝ) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hxpos : 0 < (x : ℝ) := hXpos.trans_le x.property
  have hm := (reflected_weight_hasDerivAt ν hxpos).hasDerivWithinAt (s := Ici X)
  have hu := correction_hasDerivWithinAt_of_equation hν hX hcut F hF x.property
  have hd := hm.fun_mul ((hasDerivAt_const (x : ℝ) 1).hasDerivWithinAt.fun_add hu)
  simpa only [auxiliaryJet, zero_add] using hd.congr_of_mem
    (fun y hy => congrArg Prod.fst (auxiliaryJet_on_ray ν hXpos F hy)) x.property

theorem auxiliaryJet_velocity_hasDerivWithinAt {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    (x : Ici X) :
    HasDerivWithinAt
      (fun y : ℝ => (auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F
        (rightRetraction X y)).2)
      (((x : ℝ) ^ 2 / 4 - ν / 2) *
        (auxiliaryJet ν (lt_of_lt_of_le (by norm_num) hX) F x).1) (Ici X) (x : ℝ) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hxpos : 0 < (x : ℝ) := hXpos.trans_le x.property
  have hm := (reflected_weight_hasDerivAt ν hxpos).hasDerivWithinAt (s := Ici X)
  have hm2 := (reflected_weight_deriv_hasDerivAt ν hxpos).hasDerivWithinAt (s := Ici X)
  have hu := correction_hasDerivWithinAt_of_equation hν hX hcut F hF x.property
  have hS := correctionSlope_hasDerivWithinAt ν hXpos F x.property
  have hd := (hm2.fun_mul ((hasDerivAt_const (x : ℝ) 1).hasDerivWithinAt.fun_add hu)).fun_add
    (hm.fun_mul hS)
  have heq : ∀ y ∈ Ici X,
      (auxiliaryJet ν hXpos F (rightRetraction X y)).2 =
        deriv (fun r : ℝ => weight ν (-r)) y * (1 + correction X F y) +
          weight ν (-y) * correctionSlope ν X F y := by
    intro y hy
    rw [congrArg Prod.snd (auxiliaryJet_on_ray ν hXpos F hy),
      reflected_weight_deriv ν (hXpos.trans_le hy)]
  have hc := hd.congr_of_mem heq x.property
  convert hc using 1
  dsimp only [auxiliaryJet, tailFactor, correction, modelCoefficient]
  rw [reflected_weight_deriv ν hxpos]
  field_simp [hxpos.ne']
  ring

end GiantVortex.PrivateWeberAuxiliaryModelJet

end
