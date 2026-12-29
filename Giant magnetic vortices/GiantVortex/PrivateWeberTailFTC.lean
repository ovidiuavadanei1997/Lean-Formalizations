module

public import GiantVortex.PrivateWeberTailFactorization
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tail FTC and the actual correction equation on the CLOSED positive ray.
All cutoff derivatives are within Ici X. No ordinary derivative of the clamp
is asserted at X; ordinary derivatives are extracted only for x>X. -/

public section

open Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateWeberTailFTC

open PrivateWeberVolterra PrivateWeberModelKernel PrivateWeberKernelContinuity
open PrivateWeberTailIntegrability PrivateWeberTailFactorization

theorem tail_integral_hasDerivWithinAt {X x : ℝ} {f : ℝ → ℝ}
    (hX : 0 < X) (hf : IntegrableOn f (Ici X))
    (hc : ContinuousOn f (Ioi 0)) (hx : X ≤ x) :
    HasDerivWithinAt (fun y : ℝ => ∫ s : ℝ in Ici y, f s) (-f x) (Ici X) x := by
  have hxpos : 0 < x := hX.trans_le hx
  have hi : IntervalIntegrable f volume X x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (hf.mono_set (fun _ hs => hs.1.le))
  have hfinite := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hxpos)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hxpos))
  have hd : HasDerivAt
      (fun y : ℝ => (∫ s : ℝ in Ici X, f s) - ∫ s : ℝ in X..y, f s) (-f x) x := by
    convert (hasDerivAt_const x (∫ s : ℝ in Ici X, f s)).sub hfinite using 1
    simp only [zero_sub]
  apply hd.hasDerivWithinAt.congr_of_mem ?_ hx
  intro y hy
  have hdiff := intervalIntegral.integral_Ici_sub_Ici' hf
    (hf.mono_set (Ici_subset_Ici.mpr hy))
  linarith only [hdiff]

theorem tailA_hasDerivWithinAt {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) {x : ℝ} (hx : X ≤ x) :
    HasDerivWithinAt (tailA ν X F) (-aIntegrand ν X F x) (Ici X) x := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  exact tail_integral_hasDerivWithinAt hXpos (aIntegrand_integrableOn hν hX hcut F)
    (fun s hs => (aIntegrand_continuousAt ν hXpos F hs).continuousWithinAt) hx

theorem tailB_hasDerivWithinAt (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) {x : ℝ} (hx : X ≤ x) :
    HasDerivWithinAt (tailB ν X F) (-bIntegrand ν X F x) (Ici X) x := by
  exact tail_integral_hasDerivWithinAt hX (bIntegrand_integrableOn ν hX F)
    (fun s hs => (bIntegrand_continuousAt ν X F hs).continuousWithinAt) hx

theorem tailB_continuous_ray (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) : Continuous (fun x : Ici X => tailB ν X F (x : ℝ)) := by
  have hc : ContinuousOn (tailB ν X F) (Ici X) :=
    fun x hx => (tailB_hasDerivWithinAt ν hX F hx).continuousWithinAt
  exact hc.domRestrict

@[expose] noncomputable def correctionSlope
    (ν X : ℝ) (F : Ici X →ᵇ ℝ) (x : ℝ) : ℝ :=
  modelCoefficient ν * positiveDensity ν x * tailB ν X F x

theorem correction_hasDerivWithinAt_of_equation {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    {x : ℝ} (hx : X ≤ x) :
    HasDerivWithinAt (correction X F) (correctionSlope ν X F x) (Ici X) x := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hxpos : 0 < x := hXpos.trans_le hx
  have hA := tailA_hasDerivWithinAt hν hX hcut F hx
  have hB := tailB_hasDerivWithinAt ν hXpos F hx
  have hQ := (finitePrimitive_hasDerivAt ν hXpos hxpos).hasDerivWithinAt (s := Ici X)
  have hd := (hA.sub (hQ.mul hB)).const_mul (-modelCoefficient ν)
  have hc := hd.congr_of_mem
    (fun y hy => correction_eq_factorized_of_equation hν hX hcut F hF hy) hx
  convert hc using 1
  dsimp only [correctionSlope, aIntegrand, bIntegrand]
  ring

theorem correction_hasDerivAt_of_equation {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    {x : ℝ} (hx : X < x) :
    HasDerivAt (correction X F) (correctionSlope ν X F x) x :=
  (correction_hasDerivWithinAt_of_equation hν hX hcut F hF hx.le).hasDerivAt
    (Ici_mem_nhds hx)

theorem correction_derivWithin_eq_slope {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    {x : ℝ} (hx : X ≤ x) :
    derivWithin (correction X F) (Ici X) x = correctionSlope ν X F x :=
  (correction_hasDerivWithinAt_of_equation hν hX hcut F hF hx).derivWithin
    (uniqueDiffOn_Ici X x hx)

theorem weighted_correction_derivWithin_eq {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    {x : ℝ} (hx : X ≤ x) :
    weight ν (-x) ^ 2 * derivWithin (correction X F) (Ici X) x =
      modelCoefficient ν * tailB ν X F x := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx)
  rw [correction_derivWithin_eq_slope hν hX hcut F hF hx]
  dsimp only [correctionSlope, positiveDensity, inverseSquare]
  field_simp [(weight_pos ν (neg_neg_of_pos hxpos)).ne']

theorem weighted_correction_ODE_within {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    {x : ℝ} (hx : X ≤ x) :
    HasDerivWithinAt
      (fun y : ℝ => weight ν (-y) ^ 2 * derivWithin (correction X F) (Ici X) y)
      (-modelCoefficient ν * weight ν (-x) ^ 2 * tailFactor X F x) (Ici X) x := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hd := (tailB_hasDerivWithinAt ν hXpos F hx).const_mul (modelCoefficient ν)
  have hc := hd.congr_of_mem
    (fun y hy => weighted_correction_derivWithin_eq hν hX hcut F hF hy) hx
  convert hc using 1
  dsimp only [bIntegrand]
  ring

end GiantVortex.PrivateWeberTailFTC

end
