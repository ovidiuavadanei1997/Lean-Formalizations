module

public import GiantVortex.PrivateWeberVolterraPrelude
public import GiantVortex.PrivateWeberKernelContinuity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal actual Weber integrands, genuine half-line integrability and
support-sensitive integral bounds. No BCF output or model solution is selected. -/

public section

open Real Set MeasureTheory Filter
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberActualIntegrals

open PrivateWeberVolterra

@[expose] noncomputable def inhomogeneousIntegrand (ν x s : ℝ) : ℝ :=
  reflectedKernel ν x s / s ^ 2

@[expose] noncomputable def linearIntegrand
    (ν X : ℝ) (F : Ici X →ᵇ ℝ) (x s : ℝ) : ℝ :=
  reflectedKernel ν x s * extendRight X F s / s ^ 4

theorem inverse_power_integrableOn (n : ℕ) (hn : 1 < n) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (fun s : ℝ => 1 / s ^ n) (Ici Y) := by
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  refine (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hnR) hY).congr_fun ?_ measurableSet_Ioi
  intro s hs
  change s ^ (-(n : ℝ)) = 1 / s ^ n
  simp only [Real.rpow_neg (hY.trans hs).le, Real.rpow_natCast, one_div]

theorem two_over_cube_integrableOn {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (fun s : ℝ => 2 / s ^ 3) (Ici Y) := by
  simpa only [IntegrableOn, div_eq_mul_inv, one_mul] using
    (inverse_power_integrableOn 3 (by norm_num) hY).const_mul (2 : ℝ)

theorem two_const_over_fifth_integrableOn (A : ℝ) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (fun s : ℝ => 2 * A / s ^ 5) (Ici Y) := by
  simpa only [IntegrableOn, div_eq_mul_inv, one_mul] using
    (inverse_power_integrableOn 5 (by norm_num) hY).const_mul (2 * A)

theorem integral_two_over_cube_Ici {Y : ℝ} (hY : 0 < Y) :
    (∫ s : ℝ in Ici Y, 2 / s ^ 3) = 1 / Y ^ 2 := by
  rw [integral_Ici_eq_integral_Ioi]
  calc
    (∫ s : ℝ in Ioi Y, 2 / s ^ 3) =
        2 * ∫ s : ℝ in Ioi Y, s ^ (-3 : ℝ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 2 / s ^ 3 = 2 * s ^ (-3 : ℝ)
      simp only [Real.rpow_neg (hY.trans hs).le, Real.rpow_ofNat, div_eq_mul_inv]
    _ = 1 / Y ^ 2 := by
      rw [integral_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hY]
      rw [show (-3 : ℝ) + 1 = -2 by norm_num,
        Real.rpow_neg hY.le, Real.rpow_ofNat]
      field_simp [hY.ne'] <;> ring

theorem integral_two_over_fifth_Ici {Y : ℝ} (hY : 0 < Y) :
    (∫ s : ℝ in Ici Y, 2 / s ^ 5) = 1 / (2 * Y ^ 4) := by
  rw [integral_Ici_eq_integral_Ioi]
  calc
    (∫ s : ℝ in Ioi Y, 2 / s ^ 5) =
        2 * ∫ s : ℝ in Ioi Y, s ^ (-5 : ℝ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 2 / s ^ 5 = 2 * s ^ (-5 : ℝ)
      simp only [Real.rpow_neg (hY.trans hs).le, Real.rpow_ofNat, div_eq_mul_inv]
    _ = 1 / (2 * Y ^ 4) := by
      rw [integral_Ioi_rpow_of_lt (a := (-5 : ℝ)) (by norm_num) hY]
      rw [show (-5 : ℝ) + 1 = -4 by norm_num,
        Real.rpow_neg hY.le, Real.rpow_ofNat]
      field_simp [hY.ne'] <;> ring

theorem integral_two_const_over_fifth_Ici (A : ℝ) {Y : ℝ} (hY : 0 < Y) :
    (∫ s : ℝ in Ici Y, 2 * A / s ^ 5) = A / (2 * Y ^ 4) := by
  calc
    (∫ s : ℝ in Ici Y, 2 * A / s ^ 5) =
        A * ∫ s : ℝ in Ici Y, 2 / s ^ 5 := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ici
      intro s _
      ring
    _ = A / (2 * Y ^ 4) := by rw [integral_two_over_fifth_Ici hY]; ring

theorem reflectedKernel_continuousOn_second (ν : ℝ) {X : ℝ} (hX : 0 < X) (x : Ici X) :
    ContinuousOn (fun s : ℝ => reflectedKernel ν (x : ℝ) s) (Ici X) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun s : Ici X =>
    PrivateWeberModelKernel.kernel ν (-(x : ℝ)) (-(s : ℝ)))
  exact (PrivateWeberKernelContinuity.actual_kernel_joint_continuous ν hX).comp
    (continuous_const.prodMk continuous_id)

theorem inhomogeneousIntegrand_continuousOn (ν : ℝ) {X : ℝ}
    (hX : 0 < X) (x : Ici X) :
    ContinuousOn (inhomogeneousIntegrand ν (x : ℝ)) (Ici X) := by
  change ContinuousOn (fun s : ℝ => reflectedKernel ν (x : ℝ) s / s ^ 2) (Ici X)
  exact (reflectedKernel_continuousOn_second ν hX x).div
    (continuousOn_id.pow 2) (fun s hs => pow_ne_zero 2 (hX.trans_le hs).ne')

theorem linearIntegrand_continuousOn (ν : ℝ) {X : ℝ}
    (hX : 0 < X) (F : Ici X →ᵇ ℝ) (x : Ici X) :
    ContinuousOn (linearIntegrand ν X F (x : ℝ)) (Ici X) := by
  change ContinuousOn
    (fun s : ℝ => reflectedKernel ν (x : ℝ) s * extendRight X F s / s ^ 4) (Ici X)
  exact ((reflectedKernel_continuousOn_second ν hX x).mul
    (extendRight X F).continuous.continuousOn).div
      (continuousOn_id.pow 4) (fun s hs => pow_ne_zero 4 (hX.trans_le hs).ne')

theorem norm_inhomogeneousIntegrand_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (x : Ici X) {s : ℝ} (hs : X ≤ s) :
    ‖inhomogeneousIntegrand ν (x : ℝ) s‖ ≤ 2 / s ^ 3 := by
  have hk := reflectedKernel_over_square_bounds hν hX hcut x.property hs
  change ‖reflectedKernel ν (x : ℝ) s / s ^ 2‖ ≤ _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hk.1] using hk.2

theorem norm_linearIntegrand_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) {s : ℝ} (hs : X ≤ s) :
    ‖linearIntegrand ν X F (x : ℝ) s‖ ≤ 2 * ‖F‖ / s ^ 5 := by
  have hk := reflectedKernel_over_fourth_bounds hν hX hcut x.property hs
  have hsplit : linearIntegrand ν X F (x : ℝ) s =
      (reflectedKernel ν (x : ℝ) s / s ^ 4) * extendRight X F s := by
    dsimp only [linearIntegrand]
    ring
  rw [hsplit, norm_mul, Real.norm_eq_abs, abs_of_nonneg hk.1, Real.norm_eq_abs]
  calc
    reflectedKernel ν (x : ℝ) s / s ^ 4 * |extendRight X F s| ≤
        reflectedKernel ν (x : ℝ) s / s ^ 4 * ‖F‖ :=
      mul_le_mul_of_nonneg_left (extendRight_abs_le X F s) hk.1
    _ ≤ (2 / s ^ 5) * ‖F‖ := mul_le_mul_of_nonneg_right hk.2 (norm_nonneg F)
    _ = 2 * ‖F‖ / s ^ 5 := by ring

theorem inhomogeneousIntegrand_integrableOn {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) (x : Ici X) :
    IntegrableOn (inhomogeneousIntegrand ν (x : ℝ)) (Ici X) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  apply (two_over_cube_integrableOn hXpos).mono'
    ((inhomogeneousIntegrand_continuousOn ν hXpos x).aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact norm_inhomogeneousIntegrand_le hν hX hcut x hs

theorem linearIntegrand_integrableOn {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    IntegrableOn (linearIntegrand ν X F (x : ℝ)) (Ici X) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  apply (two_const_over_fifth_integrableOn ‖F‖ hXpos).mono'
    ((linearIntegrand_continuousOn ν hXpos F x).aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact norm_linearIntegrand_le hν hX hcut F x hs

theorem inhomogeneous_integral_support (ν X : ℝ) (x : Ici X) :
    (∫ s : ℝ in Ici X, inhomogeneousIntegrand ν (x : ℝ) s) =
      ∫ s : ℝ in Ici (x : ℝ), inhomogeneousIntegrand ν (x : ℝ) s := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (Ici_subset_Ici.mpr x.property)
  intro s hs
  have hsx : s < (x : ℝ) := lt_of_not_ge hs.2
  simp only [inhomogeneousIntegrand, reflectedKernel_zero_of_lt ν hsx, zero_div]

theorem linear_integral_support (ν X : ℝ) (F : Ici X →ᵇ ℝ) (x : Ici X) :
    (∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s) =
      ∫ s : ℝ in Ici (x : ℝ), linearIntegrand ν X F (x : ℝ) s := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (Ici_subset_Ici.mpr x.property)
  intro s hs
  have hsx : s < (x : ℝ) := lt_of_not_ge hs.2
  simp only [linearIntegrand, reflectedKernel_zero_of_lt ν hsx, zero_mul, zero_div]

theorem abs_inhomogeneous_integral_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) (x : Ici X) :
    |∫ s : ℝ in Ici X, inhomogeneousIntegrand ν (x : ℝ) s| ≤ 1 / (x : ℝ) ^ 2 := by
  have hxpos : 0 < (x : ℝ) := lt_of_lt_of_le (by norm_num) (hX.trans x.property)
  rw [inhomogeneous_integral_support]
  have hbound : ∀ᵐ s ∂volume.restrict (Ici (x : ℝ)),
      ‖inhomogeneousIntegrand ν (x : ℝ) s‖ ≤ 2 / s ^ 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact norm_inhomogeneousIntegrand_le hν hX hcut x (x.property.trans hs)
  have hb := norm_integral_le_of_norm_le (two_over_cube_integrableOn hxpos) hbound
  rw [integral_two_over_cube_Ici hxpos] at hb
  simpa only [Real.norm_eq_abs] using hb

theorem abs_linear_integral_le {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    |∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s| ≤
      ‖F‖ / (2 * (x : ℝ) ^ 4) := by
  have hxpos : 0 < (x : ℝ) := lt_of_lt_of_le (by norm_num) (hX.trans x.property)
  rw [linear_integral_support]
  have hbound : ∀ᵐ s ∂volume.restrict (Ici (x : ℝ)),
      ‖linearIntegrand ν X F (x : ℝ) s‖ ≤ 2 * ‖F‖ / s ^ 5 := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact norm_linearIntegrand_le hν hX hcut F x (x.property.trans hs)
  have hb := norm_integral_le_of_norm_le
    (two_const_over_fifth_integrableOn ‖F‖ hxpos) hbound
  rw [integral_two_const_over_fifth_Ici ‖F‖ hxpos] at hb
  simpa only [Real.norm_eq_abs] using hb

end GiantVortex.PrivateWeberActualIntegrals

end
