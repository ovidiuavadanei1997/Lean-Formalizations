module

public import GiantVortex.IntervalTrace
import Mathlib.MeasureTheory.Function.Holder

/-!
# L² control of interval representatives

Cauchy–Schwarz turns the generic fundamental theorem into endpoint and
increment bounds. Constants depend only on the interval length; no equation
or boundary condition is assumed.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.IntervalCalculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Cauchy–Schwarz on a finite interval, with the literal integral normalization. -/
theorem integral_norm_le_sqrt_length_mul_sqrt_integral_sq {f : ℝ → F} {a b : ℝ}
    (hab : a ≤ b) (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    (∫ t in a..b, ‖f t‖) ≤ Real.sqrt (b - a) *
      Real.sqrt (∫ t in Icc a b, ‖f t‖ ^ 2) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Icc a b))
    Real.HolderConjugate.two_two (memLp_const (1 : ℝ))
    (show MemLp (fun t => ‖f t‖) (ENNReal.ofReal 2) (volume.restrict (Icc a b)) from
      by simpa only [ENNReal.ofReal_ofNat] using hf.norm)
  simpa only [norm_one, norm_norm, one_mul, Real.rpow_two, one_pow,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab,
    Real.sqrt_eq_rpow, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc] using h

/-- Both endpoint values, and every interior value, are bounded by the two L² energies. -/
theorem norm_le_l2_energy_ae_derivative {f g : ℝ → F} {a b x : ℝ}
    (hab : a < b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hf2 : MemLp f 2 (volume.restrict (Icc a b)))
    (hg2 : MemLp g 2 (volume.restrict (Icc a b)))
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t) (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ (b - a)⁻¹ * (Real.sqrt (b - a) *
      Real.sqrt (∫ t in Icc a b, ‖f t‖ ^ 2)) +
      Real.sqrt (b - a) * Real.sqrt (∫ t in Icc a b, ‖g t‖ ^ 2) := by
  exact (norm_le_average_add_integral_ae_derivative hab hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
      (hg2.integrable (by norm_num))) hd hx).trans
      (add_le_add
        (mul_le_mul_of_nonneg_left
          (integral_norm_le_sqrt_length_mul_sqrt_integral_sq hab.le hf2)
          (inv_nonneg.mpr (sub_nonneg.mpr hab.le)))
        (integral_norm_le_sqrt_length_mul_sqrt_integral_sq hab.le hg2))

/-- A square-integrable a.e. derivative gives the ordered half-Hölder estimate. -/
theorem norm_sub_le_sqrt_sub_mul_l2_ae_derivative {f g : ℝ → F} {a b x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg2 : MemLp g 2 (volume.restrict (Icc a b)))
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    ‖f y - f x‖ ≤ Real.sqrt (y - x) * Real.sqrt (∫ t in Icc a b, ‖g t‖ ^ 2) := by
  exact calc
    ‖f y - f x‖ = ‖∫ t in x..y, g t‖ := congrArg norm
      (integral_eq_sub_on_subinterval hf
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (hx.1.trans hx.2)).2
          (hg2.integrable (by norm_num))) hd hx hy).symm
    _ ≤ ∫ t in x..y, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hxy
    _ ≤ Real.sqrt (y - x) * Real.sqrt (∫ t in Icc x y, ‖g t‖ ^ 2) :=
      integral_norm_le_sqrt_length_mul_sqrt_integral_sq hxy
        (hg2.mono_measure (Measure.restrict_mono (Icc_subset_Icc hx.1 hy.2) le_rfl))
    _ ≤ Real.sqrt (y - x) * Real.sqrt (∫ t in Icc a b, ‖g t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (setIntegral_mono_set
          (hg2.integrable_norm_pow (by decide))
          (Eventually.of_forall fun t => sq_nonneg ‖g t‖)
          (Eventually.of_forall (Icc_subset_Icc hx.1 hy.2))))
        (Real.sqrt_nonneg _)

/-- The half-Hölder estimate is valid for all pairs of points, including endpoints. -/
theorem norm_sub_le_sqrt_dist_mul_l2_ae_derivative {f g : ℝ → F} {a b x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg2 : MemLp g 2 (volume.restrict (Icc a b)))
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f y - f x‖ ≤ Real.sqrt |y - x| * Real.sqrt (∫ t in Icc a b, ‖g t‖ ^ 2) := by
  exact (le_total x y).elim
    (fun hxy => by simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using
      norm_sub_le_sqrt_sub_mul_l2_ae_derivative hf hg2 hd hx hy hxy)
    (fun hyx => by simpa only [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] using
      norm_sub_le_sqrt_sub_mul_l2_ae_derivative hf hg2 hd hy hx hyx)

end GiantVortex.IntervalCalculus
end
