module

public import GiantVortex.WeberActualVolterraDerivative
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Actual improper moments for the scalar kernel identity. A genuine
Gaussian coefficient envelope and an actual kernel bound produce the
primitive-product L1 before any finite-primitive factorization is used. -/

public section

open Real Set MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineScalarPrimitiveMomentProducerV1

open WeberActualModelKernel

/-- Gaussian input and the actual kernel bound produce true coefficient,
primitive-product and literal kernel-row integrability for every BCF input.
Actual D²*q*F integrability and outer L1 have the separate forcing producer. -/
theorem actual_primitive_product_and_kernel_rows_integrable
    {c C Q b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (D q : C(Iic c, ℝ)) (hD : ∀ x, 0 < D x)
    (hK : ∀ x t : ℝ, x ≤ c → t ≤ c → kernel D x t ≤ C)
    (hq : ∀ t : ℝ, t ≤ c → |clamp q t| ≤ Q * exp (-b * t ^ 2))
    (F : Iic c →ᵇ ℝ) :
    IntegrableOn (clamp q) (Iic c) ∧
      IntegrableOn (fun t : ℝ => inversePrimitive D c t *
        (clamp D t ^ 2 * clamp q t * extendBCF F t)) (Iic c) ∧
      ∀ x : ℝ, x ≤ c →
        IntegrableOn (fun t : ℝ => kernel D x t * clamp q t * extendBCF F t) (Iic x) := by
  have hgauss : Integrable (fun t : ℝ => exp (-b * t ^ 2)) := integrable_exp_neg_mul_sq hb
  have hqi : IntegrableOn (clamp q) (Iic c) := by
    apply (hgauss.integrableOn.const_mul Q).mono' (clamp_continuous q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simpa only [Real.norm_eq_abs] using hq t ht
  have hprod : Continuous (fun t : ℝ => inversePrimitive D c t *
      (clamp D t ^ 2 * clamp q t * extendBCF F t)) :=
    (inversePrimitive_continuous D hD c).mul
      ((((clamp_continuous D).pow 2).mul (clamp_continuous q)).mul (extendBCF_continuous F))
  have hPi : IntegrableOn (fun t : ℝ => inversePrimitive D c t *
      (clamp D t ^ 2 * clamp q t * extendBCF F t)) (Iic c) := by
    apply ((hqi.abs.const_mul C).mul_const ‖F‖).mono' hprod.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have he : inversePrimitive D c t *
        (clamp D t ^ 2 * clamp q t * extendBCF F t) =
          -kernel D c t * clamp q t * extendBCF F t := by
      rw [← mul_assoc, ← mul_assoc, primitive_times_square_eq_neg_kernel D hD ht]
    rw [he, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (kernel_nonneg D c t)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hK c t le_rfl ht) (abs_nonneg _))
      (extendBCF_abs_le_norm F t) (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))
  refine ⟨hqi, hPi, ?_⟩
  intro x hx
  have hkcont : Continuous (fun t : ℝ => kernel D x t) :=
    (kernel_joint_continuous D hD).comp (continuous_const.prodMk continuous_id)
  have hc := (hkcont.mul (clamp_continuous q)).mul (extendBCF_continuous F)
  apply (((hqi.mono_set (Iic_subset_Iic.mpr hx)).abs.const_mul C).mul_const ‖F‖).mono'
    hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (kernel_nonneg D x t)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hK x t hx (ht.trans hx)) (abs_nonneg _))
    (extendBCF_abs_le_norm F t) (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))

end GiantVortex.LeftlineScalarPrimitiveMomentProducerV1

end
