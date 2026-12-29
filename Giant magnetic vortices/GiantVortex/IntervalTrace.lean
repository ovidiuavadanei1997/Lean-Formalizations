module

public import GiantVortex.IntervalWeakDerivative
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Representatives and endpoint estimates on a finite interval

These are generic Banach-valued analytic lemmas. Equality almost everywhere
on the open interval determines continuous representatives at both endpoints.
No boundary values or differential equation are assumed.
The average-point lemma is adapted verbatim from the generic Gallery waves
`Analysis.IntervalDerivativeOscillation` module. Its full module is not imported.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal

namespace GiantVortex.IntervalCalculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Continuous representatives of the same a.e. class have identical endpoint values. -/
theorem eqOn_Icc_of_ae_eq_Ioo {f g : ℝ → F} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) : EqOn f g (Icc a b) := by
  exact (Measure.eqOn_Ioo_of_ae_eq volume hfg (hf.mono Ioo_subset_Icc_self)
    (hg.mono Ioo_subset_Icc_self)).of_subset_closure hf hg Ioo_subset_Icc_self
      (by simpa only [closure_Ioo hab.ne] using (Subset.rfl : Icc a b ⊆ Icc a b))

/-- The fundamental theorem holds between any two points of the closed interval. -/
theorem integral_eq_sub_on_subinterval {f g : ℝ → F} {a b x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ t in x..y, g t) = f y - f x := by
  exact integral_eq_sub_of_absolutelyContinuous_ae_hasDerivAt
    (hf.mono ((uIcc_subset_Icc hx hy).trans Icc_subset_uIcc))
    (hg.mono_set ((uIcc_subset_Icc hx hy).trans Icc_subset_uIcc))
    (hd.mono fun t ht hmem => ht (((uIcc_subset_Icc hx hy).trans Icc_subset_uIcc) hmem))

/-- An a.e. derivative controls increments, including at the two endpoints. -/
theorem norm_sub_le_integral_norm_ae_derivative {f g : ℝ → F} {a b x y : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f y - f x‖ ≤ ∫ t in a..b, ‖g t‖ := by
  exact calc
    ‖f y - f x‖ = ‖∫ t in x..y, g t‖ :=
      congrArg norm (integral_eq_sub_on_subinterval hf hg hd hx hy).symm
    _ ≤ |∫ t in x..y, ‖g t‖| := intervalIntegral.norm_integral_le_abs_integral_norm
    _ ≤ |∫ t in a..b, ‖g t‖| :=
      intervalIntegral.abs_integral_mono_interval
        (uIoc_subset_uIoc_of_uIcc_subset_uIcc
          ((uIcc_subset_Icc hx hy).trans Icc_subset_uIcc))
        (Eventually.of_forall fun t => norm_nonneg (g t)) hg.norm
    _ = ∫ t in a..b, ‖g t‖ := abs_of_nonneg
      (intervalIntegral.integral_nonneg (hx.1.trans hx.2) (fun t _ => norm_nonneg (g t)))

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- One point in a nondegenerate interval has norm at most the L¹ average. -/
theorem exists_norm_le_interval_average {f : ℝ → F} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) :
    ∃ x ∈ Ioc a b, ‖f x‖ ≤ (b - a)⁻¹ * ∫ t in a..b, ‖f t‖ := by
  obtain ⟨x, hx, hb⟩ := exists_le_setAverage
    (show volume (Ioc a b) ≠ 0 by
      simpa only [Real.volume_Ioc, ENNReal.ofReal_ne_zero_iff] using (sub_pos.mpr hab))
    (show volume (Ioc a b) ≠ ∞ by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    hf.norm.1
  exact ⟨x, hx, by simpa only [setAverage_eq, Real.volume_real_Ioc_of_le hab.le,
    smul_eq_mul, intervalIntegral.integral_of_le hab.le] using hb⟩

/-- The L¹ norms of a function and its a.e. derivative bound every trace. -/
theorem norm_le_average_add_integral_ae_derivative {f g : ℝ → F} {a b x : ℝ}
    (hab : a < b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t) (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ (b - a)⁻¹ * (∫ t in a..b, ‖f t‖) + ∫ t in a..b, ‖g t‖ := by
  obtain ⟨y, hy, hbound⟩ := exists_norm_le_interval_average hab hf.continuousOn.intervalIntegrable
  exact (norm_le_insert (f y) (f x)).trans (add_le_add hbound
    (norm_sub_le_integral_norm_ae_derivative hf hg hd hx (Ioc_subset_Icc_self hy)))

end GiantVortex.IntervalCalculus
end
