module

public import GiantVortex.PrivateWeberTailIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual support and factorization identities for the model Volterra integral.
The fixed-point condition below is an explicit condition of an ordinary helper. -/

public section

open Real Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberTailFactorization

open PrivateWeberVolterra PrivateWeberActualIntegrals
open PrivateWeberModelKernel PrivateWeberKernelContinuity PrivateWeberTailIntegrability

theorem volterra_integrand_integrableOn {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    IntegrableOn (fun s : ℝ => reflectedKernel ν (x : ℝ) s * tailFactor X F s)
      (Ici X) := by
  apply ((inhomogeneousIntegrand_integrableOn hν hX hcut x).add
    (linearIntegrand_integrableOn hν hX hcut F x)).congr_fun
  · intro s _
    exact (combined_integrand_eq ν X (x : ℝ) s F).symm
  · exact measurableSet_Ici

theorem volterra_integral_support (ν X : ℝ) (F : Ici X →ᵇ ℝ) (x : Ici X) :
    (∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s) =
      ∫ s : ℝ in Ici (x : ℝ), reflectedKernel ν (x : ℝ) s * tailFactor X F s := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (Ici_subset_Ici.mpr x.property)
  intro s hs
  rw [reflectedKernel_zero_of_lt ν (lt_of_not_ge hs.2), zero_mul]

theorem volterra_integral_factorization {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    (∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s) =
      tailA ν X F (x : ℝ) - finitePrimitive ν X (x : ℝ) * tailB ν X F (x : ℝ) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hA := (aIntegrand_integrableOn hν hX hcut F).mono_set
    (Ici_subset_Ici.mpr x.property)
  have hB := (bIntegrand_integrableOn ν hXpos F).mono_set
    (Ici_subset_Ici.mpr x.property)
  rw [volterra_integral_support]
  calc
    (∫ s : ℝ in Ici (x : ℝ), reflectedKernel ν (x : ℝ) s * tailFactor X F s) =
        ∫ s : ℝ in Ici (x : ℝ),
          aIntegrand ν X F s - finitePrimitive ν X (x : ℝ) * bIntegrand ν X F s := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro s hs
      dsimp only [aIntegrand, bIntegrand]
      rw [kernel_factorization ν hXpos x.property hs]
      ring
    _ = tailA ν X F (x : ℝ) - finitePrimitive ν X (x : ℝ) * tailB ν X F (x : ℝ) := by
      rw [integral_sub hA (hB.const_mul _), integral_const_mul]
      rfl

theorem correction_eq_factorized_of_equation {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ)
    (hF : ∀ x : Ici X, F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
      ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * tailFactor X F s)
    {x : ℝ} (hx : X ≤ x) :
    correction X F x = -modelCoefficient ν *
      (tailA ν X F x - finitePrimitive ν X x * tailB ν X F x) := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx)
  rw [correction, extendRight_apply_of_le X F x hx, hF ⟨x, hx⟩,
    volterra_integral_factorization hν hX hcut F ⟨x, hx⟩]
  field_simp [hxpos.ne']

end GiantVortex.PrivateWeberTailFactorization

end
