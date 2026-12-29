module

public import GiantVortex.LeftlineDampedScalarRowV1
public import GiantVortex.WeberActualFirstPrimitive
public import GiantVortex.LeftlineModelRowsV1
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual source scalar integral transport on the physical closed ray.
Actual row L1 is produced from coefficient L1 and the genuine kernel bound
before reflection, translation and removal of the causal zero region. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineDampedScalarReflectionV1

open WeberActualModelKernel LeftlineDampedScalarRowV1

/-- The actual physical kernel integral transports from the common positive
BCF carrier to the whole negative source ray. No model ODE is assumed. -/
theorem shifted_actual_kernel_integral_eq_negative {Y C : ℝ} (hC : 0 ≤ C)
    (D q : C(Iic (-Y), ℝ)) (hD : ∀ x, 0 < D x)
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C)
    (hq : IntegrableOn (clamp q) (Iic (-Y)))
    (v : Ici Y →ᵇ ℝ) (w : Iic (-Y) →ᵇ ℝ)
    (hreflect : ∀ y : Iic (-Y), w y = v
      ⟨-(y : ℝ), by change Y ≤ -(y : ℝ); simpa only [neg_neg] using neg_le_neg y.property⟩)
    (r : Ici Y) :
    IntegrableOn (fun t : ℝ => kernel D (-(r : ℝ)) (-(Y + t)) *
      clamp q (-(Y + t)) * v (projIci Y (Y + t))) (Ici 0) ∧
    IntegrableOn (fun t : ℝ => kernel D (-(r : ℝ)) t * clamp q t * extendBCF w t)
      (Iic (-(r : ℝ))) ∧
    (∫ t : ℝ in Ici 0, kernel D (-(r : ℝ)) (-(Y + t)) *
      clamp q (-(Y + t)) * v (projIci Y (Y + t))) =
      ∫ t : ℝ in Iic (-(r : ℝ)), kernel D (-(r : ℝ)) t * clamp q t * extendBCF w t := by
  let g : ℝ → ℝ := fun t => kernel D (-(r : ℝ)) t * clamp q t * extendBCF w t
  have hr : -(r : ℝ) ≤ -Y := neg_le_neg r.property
  have hc : Continuous g :=
    (((kernel_joint_continuous D hD).comp
      (continuous_const.prodMk continuous_id)).mul (clamp_continuous q)).mul
      (extendBCF_continuous w)
  have hg : IntegrableOn g (Iic (-Y)) := by
    apply ((hq.abs.const_mul C).mul_const ‖w‖).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (kernel_nonneg D _ _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hK _ t hr ht) (abs_nonneg _))
      (extendBCF_abs_le_norm w t) (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))
  have hgn : IntegrableOn g (Iic (-(r : ℝ))) := hg.mono_set (Iic_subset_Iic.mpr hr)
  have hneg : IntegrableOn (fun t : ℝ => g (-t)) (Ici Y) := hg.comp_neg_Ici
  have hshift : IntegrableOn (fun t : ℝ => g (-(Y + t))) (Ici 0) :=
    LeftlineModelRowsV1.integrableOn_Ici_add_left Y 0 (by simpa only [add_zero] using hneg)
  have hvalue (t : ℝ) (ht : 0 ≤ t) :
      extendBCF w (-(Y + t)) = v (projIci Y (Y + t)) := by
    have hz : -(Y + t) ≤ -Y := neg_le_neg (le_add_of_nonneg_right ht)
    have hp : projIci Y (Y + t) =
        (⟨Y + t, le_add_of_nonneg_right ht⟩ : Ici Y) :=
      projIci_of_mem (le_add_of_nonneg_right ht)
    simp only [extendBCF, min_eq_left hz]
    rw [hreflect, hp]
    congr 1
    apply Subtype.ext
    exact neg_neg (Y + t)
  have hpositive : IntegrableOn (fun t : ℝ =>
      kernel D (-(r : ℝ)) (-(Y + t)) * clamp q (-(Y + t)) *
        v (projIci Y (Y + t))) (Ici 0) := by
    apply hshift.congr_fun ?_ measurableSet_Ici
    intro t ht
    dsimp only [g]
    rw [hvalue t ht]
  have htruncate : (∫ t : ℝ in Iic (-Y), g t) =
      ∫ t : ℝ in Iic (-(r : ℝ)), g t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      (Iic_subset_Iic.mpr hr)
    intro t ht
    have hrs : -(r : ℝ) < t := lt_of_not_ge ht.2
    dsimp only [g]
    rw [kernel_eq_zero_of_lt D hrs, zero_mul, zero_mul]
  refine ⟨hpositive, hgn, ?_⟩
  calc
    _ = ∫ t : ℝ in Ici 0, g (-(Y + t)) := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      dsimp only [g]
      rw [hvalue t ht]
    _ = ∫ t : ℝ in Ici Y, g (-t) := by
      simpa only [add_zero] using
        LeftlineModelRowsV1.integral_Ici_add_left (fun t : ℝ => g (-t)) Y 0
    _ = ∫ t : ℝ in Iic (-Y), g t := by
      rw [integral_Ici_eq_integral_Ioi]
      exact integral_comp_neg_Ioi Y g
    _ = _ := htruncate

/-- The output Gaussian exactly cancels the extracted scalar-row factor.
Both literal integrands have actual L1 before this equality is used. -/
theorem damped_scalar_integral_extract_output_gaussian {Y C : ℝ} (hC : 0 ≤ C)
    (D q : C(Iic (-Y), ℝ)) (hD : ∀ x, 0 < D x)
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C)
    (hq : IntegrableOn (clamp q) (Iic (-Y)))
    (v : Ici Y →ᵇ ℝ) (w : Iic (-Y) →ᵇ ℝ)
    (hreflect : ∀ y : Iic (-Y), w y = v
      ⟨-(y : ℝ), by change Y ≤ -(y : ℝ); simpa only [neg_neg] using neg_le_neg y.property⟩)
    (d : ℝ) (r : Ici Y) :
    IntegrableOn (fun t : ℝ => dampedScalarRow D q d r (projIci 0 t) *
      v (projIci Y (Y + t))) (Ici 0) ∧
      exp (-d * (r : ℝ) ^ 2) *
        (∫ t : ℝ in Ici 0, dampedScalarRow D q d r (projIci 0 t) *
          v (projIci Y (Y + t))) =
        ∫ t : ℝ in Iic (-(r : ℝ)), kernel D (-(r : ℝ)) t * clamp q t * extendBCF w t := by
  have hb := shifted_actual_kernel_integral_eq_negative hC D q hD hK hq v w hreflect r
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      dampedScalarRow D q d r (projIci 0 t) * v (projIci Y (Y + t)) =
        (kernel D (-(r : ℝ)) (-(Y + t)) * clamp q (-(Y + t)) *
          v (projIci Y (Y + t))) * exp (d * (r : ℝ) ^ 2) := by
    rw [show projIci (0 : ℝ) t = (⟨t, ht⟩ : Ici (0 : ℝ)) from projIci_of_mem ht]
    dsimp only [dampedScalarRow]
    ring
  have hi : IntegrableOn (fun t : ℝ => dampedScalarRow D q d r (projIci 0 t) *
      v (projIci Y (Y + t))) (Ici 0) := by
    have hi0 : IntegrableOn (fun t : ℝ =>
        (kernel D (-(r : ℝ)) (-(Y + t)) * clamp q (-(Y + t)) *
          v (projIci Y (Y + t))) * exp (d * (r : ℝ) ^ 2)) (Ici 0) :=
      hb.1.mul_const _
    apply hi0.congr_fun ?_ measurableSet_Ici
    intro t ht
    exact (hpoint t ht).symm
  refine ⟨hi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ici hpoint, integral_mul_const]
  have he : exp (-d * (r : ℝ) ^ 2) * exp (d * (r : ℝ) ^ 2) = 1 := by
    rw [← exp_add]
    have hz : -d * (r : ℝ) ^ 2 + d * (r : ℝ) ^ 2 = 0 := by ring
    rw [hz, exp_zero]
  calc
    _ = (exp (-d * (r : ℝ) ^ 2) * exp (d * (r : ℝ) ^ 2)) *
        (∫ t : ℝ in Ici 0, kernel D (-(r : ℝ)) (-(Y + t)) *
          clamp q (-(Y + t)) * v (projIci Y (Y + t))) := by ring
    _ = _ := by rw [he, one_mul, hb.2.2]

end GiantVortex.LeftlineDampedScalarReflectionV1

end
