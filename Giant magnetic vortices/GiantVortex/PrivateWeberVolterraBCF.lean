module

public import GiantVortex.PrivateWeberActualContinuity
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual reflected Volterra values bundled as bounded continuous functions
and a bounded linear operator. All continuity, integrability and bounds are
produced from the literal integral kernels. No physical Weber mode is defined. -/

public section

open Real Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberVolterraBCF

open PrivateWeberVolterra PrivateWeberActualIntegrals PrivateWeberActualContinuity

@[expose] noncomputable def inhomogeneousBCF {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) : Ici X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (inhomogeneousValue ν X)
    (inhomogeneousValue_continuous hν hX hcut) |modelCoefficient ν|
    (fun x => by
      simpa only [Real.norm_eq_abs] using abs_inhomogeneousValue_le hν hX hcut x)

theorem inhomogeneousBCF_apply {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) (x : Ici X) :
    inhomogeneousBCF hν hX hcut x =
      -modelCoefficient ν * (x : ℝ) ^ 2 *
        ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s / s ^ 2 := rfl

theorem norm_inhomogeneousBCF_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) :
    ‖inhomogeneousBCF hν hX hcut‖ ≤ |modelCoefficient ν| := by
  apply (BoundedContinuousFunction.norm_le (abs_nonneg _)).2
  intro x
  change ‖inhomogeneousValue ν X x‖ ≤ |modelCoefficient ν|
  simpa only [Real.norm_eq_abs] using abs_inhomogeneousValue_le hν hX hcut x

@[expose] noncomputable def linearBCF {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) : Ici X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (linearValue ν X F)
    (linearValue_continuous hν hX hcut F)
    (|modelCoefficient ν| * ‖F‖ / (2 * X ^ 2))
    (fun x => by
      simpa only [Real.norm_eq_abs] using abs_linearValue_uniform_le hν hX hcut F x)

theorem linearBCF_apply {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    linearBCF hν hX hcut F x =
      -modelCoefficient ν * (x : ℝ) ^ 2 *
        ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * extendRight X F s / s ^ 4 := rfl

theorem norm_linearBCF_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) (F : Ici X →ᵇ ℝ) :
    ‖linearBCF hν hX hcut F‖ ≤ |modelCoefficient ν| / (2 * X ^ 2) * ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
      (norm_nonneg F))).2
  intro x
  change |linearValue ν X F x| ≤ _
  exact (abs_linearValue_uniform_le hν hX hcut F x).trans_eq (by ring)

theorem linearValue_add {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F G : Ici X →ᵇ ℝ) (x : Ici X) :
    linearValue ν X (F + G) x = linearValue ν X F x + linearValue ν X G x := by
  have hadd : linearIntegrand ν X (F + G) (x : ℝ) =
      fun s => linearIntegrand ν X F (x : ℝ) s + linearIntegrand ν X G (x : ℝ) s := by
    funext s
    have hext : extendRight X (F + G) s = extendRight X F s + extendRight X G s := rfl
    dsimp only [linearIntegrand]
    rw [hext]
    ring
  change -modelCoefficient ν * (x : ℝ) ^ 2 *
      (∫ s : ℝ in Ici X, linearIntegrand ν X (F + G) (x : ℝ) s) =
    -modelCoefficient ν * (x : ℝ) ^ 2 *
      (∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s) +
    -modelCoefficient ν * (x : ℝ) ^ 2 *
      (∫ s : ℝ in Ici X, linearIntegrand ν X G (x : ℝ) s)
  rw [hadd, integral_add (linearIntegrand_integrableOn hν hX hcut F x)
    (linearIntegrand_integrableOn hν hX hcut G x), mul_add]

theorem linearValue_smul (ν X c : ℝ) (F : Ici X →ᵇ ℝ) (x : Ici X) :
    linearValue ν X (c • F) x = c * linearValue ν X F x := by
  have hsmul : linearIntegrand ν X (c • F) (x : ℝ) =
      fun s => c * linearIntegrand ν X F (x : ℝ) s := by
    funext s
    have hext : extendRight X (c • F) s = c * extendRight X F s := rfl
    dsimp only [linearIntegrand]
    rw [hext]
    ring
  change -modelCoefficient ν * (x : ℝ) ^ 2 *
      (∫ s : ℝ in Ici X, linearIntegrand ν X (c • F) (x : ℝ) s) =
    c * (-modelCoefficient ν * (x : ℝ) ^ 2 *
      (∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s))
  rw [hsmul, integral_const_mul]
  ring

@[expose] noncomputable def volterraLinearMap {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) :
    (Ici X →ᵇ ℝ) →ₗ[ℝ] (Ici X →ᵇ ℝ) where
  toFun := linearBCF hν hX hcut
  map_add' F G := BoundedContinuousFunction.ext (fun x => linearValue_add hν hX hcut F G x)
  map_smul' c F := BoundedContinuousFunction.ext
    (fun x => linearValue_smul ν X c F x)

@[expose] noncomputable def volterraOperator {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) :
    (Ici X →ᵇ ℝ) →L[ℝ] (Ici X →ᵇ ℝ) :=
  (volterraLinearMap hν hX hcut).mkContinuous (|modelCoefficient ν| / (2 * X ^ 2))
    (norm_linearBCF_le hν hX hcut)

theorem volterraOperator_apply {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    volterraOperator hν hX hcut F x =
      -modelCoefficient ν * (x : ℝ) ^ 2 *
        ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * extendRight X F s / s ^ 4 := rfl

theorem norm_volterraOperator_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) :
    ‖volterraOperator hν hX hcut‖ ≤ |modelCoefficient ν| / (2 * X ^ 2) :=
  (volterraLinearMap hν hX hcut).mkContinuous_norm_le
    (div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
    (norm_linearBCF_le hν hX hcut)

end GiantVortex.PrivateWeberVolterraBCF

end
