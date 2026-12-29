module

public import GiantVortex.PrivateWeberActualIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fixed-carrier dominated continuity and support-sensitive bounds for the
literal Weber H/L values. No BCF output or bounded linear map is selected. -/

public section

open Real Set MeasureTheory Filter
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberActualContinuity

open PrivateWeberVolterra PrivateWeberActualIntegrals

theorem reflectedKernel_continuous_first (ν : ℝ) {X : ℝ}
    (hX : 0 < X) (s : Ici X) :
    Continuous (fun x : Ici X => reflectedKernel ν (x : ℝ) (s : ℝ)) := by
  change Continuous (fun x : Ici X =>
    PrivateWeberModelKernel.kernel ν (-(x : ℝ)) (-(s : ℝ)))
  exact (PrivateWeberKernelContinuity.actual_kernel_joint_continuous ν hX).comp
    (continuous_id.prodMk continuous_const)

theorem inhomogeneous_integral_continuous {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) :
    Continuous (fun x : Ici X =>
      ∫ s : ℝ in Ici X, inhomogeneousIntegrand ν (x : ℝ) s) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  refine continuous_of_dominated
    (μ := volume.restrict (Ici X)) (bound := fun s : ℝ => 2 / s ^ 3)
    ?_ ?_ (two_over_cube_integrableOn hXpos) ?_
  · intro x
    exact (inhomogeneousIntegrand_integrableOn hν hX hcut x).aestronglyMeasurable
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact norm_inhomogeneousIntegrand_le hν hX hcut x hs
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    change Continuous (fun x : Ici X => reflectedKernel ν (x : ℝ) s / s ^ 2)
    exact (reflectedKernel_continuous_first ν hXpos ⟨s, hs⟩).div_const (s ^ 2)

theorem linear_integral_continuous {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) (F : Ici X →ᵇ ℝ) :
    Continuous (fun x : Ici X =>
      ∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  refine continuous_of_dominated
    (μ := volume.restrict (Ici X)) (bound := fun s : ℝ => 2 * ‖F‖ / s ^ 5)
    ?_ ?_ (two_const_over_fifth_integrableOn ‖F‖ hXpos) ?_
  · intro x
    exact (linearIntegrand_integrableOn hν hX hcut F x).aestronglyMeasurable
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact norm_linearIntegrand_le hν hX hcut F x hs
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    change Continuous
      (fun x : Ici X => reflectedKernel ν (x : ℝ) s * extendRight X F s / s ^ 4)
    exact ((reflectedKernel_continuous_first ν hXpos ⟨s, hs⟩).mul
      continuous_const).div_const (s ^ 4)

theorem inhomogeneousValue_continuous {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) :
    Continuous (inhomogeneousValue ν X) := by
  change Continuous (fun x : Ici X => -modelCoefficient ν * (x : ℝ) ^ 2 *
    ∫ s : ℝ in Ici X, inhomogeneousIntegrand ν (x : ℝ) s)
  exact (continuous_const.mul (continuous_subtype_val.pow 2)).mul
    (inhomogeneous_integral_continuous hν hX hcut)

theorem linearValue_continuous {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) (F : Ici X →ᵇ ℝ) :
    Continuous (linearValue ν X F) := by
  change Continuous (fun x : Ici X => -modelCoefficient ν * (x : ℝ) ^ 2 *
    ∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s)
  exact (continuous_const.mul (continuous_subtype_val.pow 2)).mul
    (linear_integral_continuous hν hX hcut F)

theorem abs_inhomogeneousValue_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) (x : Ici X) :
    |inhomogeneousValue ν X x| ≤ |modelCoefficient ν| := by
  have hxpos : 0 < (x : ℝ) := lt_of_lt_of_le (by norm_num) (hX.trans x.property)
  have hb := abs_inhomogeneous_integral_le hν hX hcut x
  change |-modelCoefficient ν * (x : ℝ) ^ 2 *
    (∫ s : ℝ in Ici X, inhomogeneousIntegrand ν (x : ℝ) s)| ≤ _
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (x : ℝ))]
  calc
    |modelCoefficient ν| * (x : ℝ) ^ 2 *
        |∫ s : ℝ in Ici X, inhomogeneousIntegrand ν (x : ℝ) s| ≤
      |modelCoefficient ν| * (x : ℝ) ^ 2 * (1 / (x : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = |modelCoefficient ν| := by field_simp [hxpos.ne'] <;> ring

theorem abs_linearValue_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    |linearValue ν X F x| ≤ |modelCoefficient ν| * ‖F‖ / (2 * (x : ℝ) ^ 2) := by
  have hxpos : 0 < (x : ℝ) := lt_of_lt_of_le (by norm_num) (hX.trans x.property)
  have hb := abs_linear_integral_le hν hX hcut F x
  change |-modelCoefficient ν * (x : ℝ) ^ 2 *
    (∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s)| ≤ _
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (x : ℝ))]
  calc
    |modelCoefficient ν| * (x : ℝ) ^ 2 *
        |∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s| ≤
      |modelCoefficient ν| * (x : ℝ) ^ 2 * (‖F‖ / (2 * (x : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = |modelCoefficient ν| * ‖F‖ / (2 * (x : ℝ) ^ 2) := by
      field_simp [hxpos.ne'] <;> ring

theorem abs_linearValue_uniform_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    |linearValue ν X F x| ≤ |modelCoefficient ν| * ‖F‖ / (2 * X ^ 2) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hxpos : 0 < (x : ℝ) := hXpos.trans_le x.property
  have hsq : X ^ 2 ≤ (x : ℝ) ^ 2 := (sq_le_sq₀ hXpos.le hxpos.le).2 x.property
  refine (abs_linearValue_le hν hX hcut F x).trans ?_
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hxpos))
    (mul_pos (by norm_num) (sq_pos_of_pos hXpos))).mpr
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
    (mul_nonneg (abs_nonneg _) (norm_nonneg F))

end GiantVortex.PrivateWeberActualContinuity

end
