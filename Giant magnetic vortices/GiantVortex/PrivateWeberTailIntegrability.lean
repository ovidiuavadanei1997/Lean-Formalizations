module

public import GiantVortex.PrivateWeberActualIntegrals
public import GiantVortex.PrivateGaussianMomentsBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal factorized model tails for a supplied auxiliary BCF.
Unelaborated ordinary proof source; no physical Weber solution is selected. -/

public section

open Real Set MeasureTheory Filter
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberTailIntegrability

open PrivateWeberVolterra PrivateWeberActualIntegrals
open PrivateWeberModelKernel PrivateWeberKernelContinuity

@[expose] noncomputable def tailFactor (X : ℝ) (F : Ici X →ᵇ ℝ) (s : ℝ) : ℝ :=
  (1 + extendRight X F s / s ^ 2) / s ^ 2

@[expose] noncomputable def aIntegrand
    (ν X : ℝ) (F : Ici X →ᵇ ℝ) (s : ℝ) : ℝ :=
  weight ν (-s) ^ 2 * finitePrimitive ν X s * tailFactor X F s

@[expose] noncomputable def bIntegrand
    (ν X : ℝ) (F : Ici X →ᵇ ℝ) (s : ℝ) : ℝ :=
  weight ν (-s) ^ 2 * tailFactor X F s

@[expose] noncomputable def tailA
    (ν X : ℝ) (F : Ici X →ᵇ ℝ) (x : ℝ) : ℝ :=
  ∫ s : ℝ in Ici x, aIntegrand ν X F s

@[expose] noncomputable def tailB
    (ν X : ℝ) (F : Ici X →ᵇ ℝ) (x : ℝ) : ℝ :=
  ∫ s : ℝ in Ici x, bIntegrand ν X F s

@[expose] noncomputable def correction (X : ℝ) (F : Ici X →ᵇ ℝ) (x : ℝ) : ℝ :=
  extendRight X F x / x ^ 2

theorem combined_integrand_eq (ν X x s : ℝ) (F : Ici X →ᵇ ℝ) :
    reflectedKernel ν x s * tailFactor X F s =
      inhomogeneousIntegrand ν x s + linearIntegrand ν X F x s := by
  dsimp only [tailFactor, inhomogeneousIntegrand, linearIntegrand]
  by_cases hs : s = 0
  · simp only [hs, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), div_zero, add_zero, mul_zero]
  · field_simp [hs]

theorem kernel_factorization (ν : ℝ) {X x s : ℝ}
    (hX : 0 < X) (hx : X ≤ x) (hxs : x ≤ s) :
    reflectedKernel ν x s = weight ν (-s) ^ 2 *
      (finitePrimitive ν X s - finitePrimitive ν X x) := by
  have hxpos : 0 < x := hX.trans_le hx
  have hspos : 0 < s := hxpos.trans_le hxs
  have hQ := finitePrimitive_difference_nonneg ν hX hxpos hxs
  exact (kernel_max_identity ν hX hxpos hspos).trans (by rw [max_eq_left hQ])

theorem kernel_at_cutoff (ν : ℝ) {X s : ℝ} (hX : 0 < X) (hs : X ≤ s) :
    reflectedKernel ν X s = weight ν (-s) ^ 2 * finitePrimitive ν X s := by
  rw [kernel_factorization ν hX le_rfl hs]
  simp only [finitePrimitive, intervalIntegral.integral_same, sub_zero]

theorem aIntegrand_eq_sum (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) {s : ℝ} (hs : X ≤ s) :
    aIntegrand ν X F s =
      inhomogeneousIntegrand ν X s + linearIntegrand ν X F X s := by
  rw [aIntegrand, ← kernel_at_cutoff ν hX hs]
  exact combined_integrand_eq ν X X s F

theorem aIntegrand_integrableOn {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) : IntegrableOn (aIntegrand ν X F) (Ici X) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  apply ((inhomogeneousIntegrand_integrableOn hν hX hcut ⟨X, le_rfl⟩).add
    (linearIntegrand_integrableOn hν hX hcut F ⟨X, le_rfl⟩)).congr_fun
  · intro s hs
    exact (aIntegrand_eq_sum ν hXpos F hs).symm
  · exact measurableSet_Ici

theorem reflected_weight_square_div_pow (ν : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    weight ν (-s) ^ 2 / s ^ n =
      PrivateGaussianMoments.density (ν - 1 - (n : ℝ)) (1 / 2) s := by
  rw [weight_square ν (neg_neg_of_pos hs)]
  simp only [neg_neg, neg_sq]
  dsimp only [PrivateGaussianMoments.density]
  rw [Real.rpow_sub hs (ν - 1) (n : ℝ), Real.rpow_natCast]
  rw [show -(s ^ 2) / 2 = -(1 / 2 : ℝ) * s ^ 2 by ring]
  ring

theorem bIntegrand_eq_gaussian_sum (ν X : ℝ) (F : Ici X →ᵇ ℝ)
    {s : ℝ} (hs : 0 < s) :
    bIntegrand ν X F s =
      PrivateGaussianMoments.density (ν - 3) (1 / 2) s +
      PrivateGaussianMoments.density (ν - 5) (1 / 2) s * extendRight X F s := by
  have h2 := reflected_weight_square_div_pow ν 2 hs
  have h4 := reflected_weight_square_div_pow ν 4 hs
  norm_num only [Nat.cast_ofNat] at h2 h4
  rw [show ν - 1 - (2 : ℝ) = ν - 3 by ring] at h2
  rw [show ν - 1 - (4 : ℝ) = ν - 5 by ring] at h4
  rw [← h2, ← h4]
  dsimp only [bIntegrand, tailFactor]
  field_simp [hs.ne']

theorem gaussian_times_extension_integrableOn (r : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) :
    IntegrableOn (fun s : ℝ => PrivateGaussianMoments.density r (1 / 2) s *
      extendRight X F s) (Ici X) := by
  have hcont : ContinuousOn
      (fun s : ℝ => PrivateGaussianMoments.density r (1 / 2) s * extendRight X F s)
      (Ici X) := by
    intro s hs
    exact ((PrivateGaussianMoments.density_continuousAt r (1 / 2)
      (hX.trans_le hs)).mul (extendRight X F).continuous.continuousAt).continuousWithinAt
  apply ((PrivateGaussianMoments.density_integrableOn r (b := (1 / 2 : ℝ)) (by norm_num) hX).const_mul ‖F‖).mono'
    (hcont.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hρ := (PrivateGaussianMoments.density_pos r (1 / 2) (hX.trans_le hs)).le
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hρ, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (extendRight_abs_le X F s) hρ).trans_eq (by ring)

theorem bIntegrand_integrableOn (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) : IntegrableOn (bIntegrand ν X F) (Ici X) := by
  apply ((PrivateGaussianMoments.density_integrableOn (ν - 3) (b := (1 / 2 : ℝ)) (by norm_num) hX).add
    (gaussian_times_extension_integrableOn (ν - 5) hX F)).congr_fun
  · intro s hs
    exact (bIntegrand_eq_gaussian_sum ν X F (hX.trans_le hs)).symm
  · exact measurableSet_Ici

theorem tailFactor_continuousAt (X : ℝ) (F : Ici X →ᵇ ℝ)
    {s : ℝ} (hs : 0 < s) : ContinuousAt (tailFactor X F) s := by
  exact (continuousAt_const.add ((extendRight X F).continuous.continuousAt.div
    (continuousAt_id.pow 2) (pow_ne_zero 2 hs.ne'))).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hs.ne')

theorem aIntegrand_continuousAt (ν : ℝ) {X : ℝ} (hX : 0 < X)
    (F : Ici X →ᵇ ℝ) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (aIntegrand ν X F) s := by
  exact ((((weight_continuousAt ν (neg_neg_of_pos hs)).comp continuousAt_id.neg).pow 2).mul
    (finitePrimitive_hasDerivAt ν hX hs).continuousAt).mul
      (tailFactor_continuousAt X F hs)

theorem bIntegrand_continuousAt (ν X : ℝ) (F : Ici X →ᵇ ℝ)
    {s : ℝ} (hs : 0 < s) : ContinuousAt (bIntegrand ν X F) s := by
  exact (((weight_continuousAt ν (neg_neg_of_pos hs)).comp continuousAt_id.neg).pow 2).mul
    (tailFactor_continuousAt X F hs)

end GiantVortex.PrivateWeberTailIntegrability

end
