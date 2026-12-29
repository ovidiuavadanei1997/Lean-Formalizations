module

public import GiantVortex.CHMOGreenKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted estimates for the CHMO left-tail convolution

The estimates below derive convergence and quantitative bounds from an actual
exponential majorant. They do not assert nonlinear germ or interface existence.
Only the forcing on the specified negative half-line enters the hypotheses.
-/

public section

open MeasureTheory Set

namespace GiantVortex.CHMO

/-- The left Green kernel is nonnegative on its integration region. -/
theorem left_kernel_nonneg {q x t : ℝ} (hq : 0 < q) (htx : t ≤ x) :
    0 ≤ Real.sinh (q * (x - t)) / q := by
  exact div_nonneg
    (Real.sinh_nonneg_iff.mpr (mul_nonneg hq.le (sub_nonneg.mpr htx))) hq.le

/-- A pointwise forcing majorant propagates through the positive kernel. -/
theorem left_kernel_mul_abs_le {q p M x t : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (htx : t ≤ x) (hf : |f t| ≤ M * Real.exp (p * t)) :
    |Real.sinh (q * (x - t)) / q * f t| ≤
      M * (Real.sinh (q * (x - t)) / q * Real.exp (p * t)) := by
  rw [abs_mul, abs_of_nonneg (left_kernel_nonneg hq htx)]
  calc
    Real.sinh (q * (x - t)) / q * |f t| ≤
        Real.sinh (q * (x - t)) / q * (M * Real.exp (p * t)) :=
      mul_le_mul_of_nonneg_left hf (left_kernel_nonneg hq htx)
    _ = _ := by ring

/-- Exponential forcing control gives genuine integrability of the convolution. -/
theorem integrableOn_left_kernel_mul_of_bound {q p M x : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f (volume.restrict (Iic x)))
    (hb : ∀ t ∈ Iic x, |f t| ≤ M * Real.exp (p * t)) :
    IntegrableOn (fun t : ℝ => Real.sinh (q * (x - t)) / q * f t) (Iic x) := by
  have hk : Continuous (fun t : ℝ => Real.sinh (q * (x - t)) / q) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => Real.sinh (q * (x - t)) / q * f t)
      (volume.restrict (Iic x)) := hk.aestronglyMeasurable.mul hf
  have hdom := (integrableOn_left_kernel_exp hq hqp x).const_mul M
  have hnorm : ∀ᵐ t ∂volume.restrict (Iic x),
      ‖Real.sinh (q * (x - t)) / q * f t‖ ≤
        ‖M * (Real.sinh (q * (x - t)) / q * Real.exp (p * t))‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have hkpos := left_kernel_nonneg hq ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hM (mul_nonneg hkpos (Real.exp_pos _).le))]
    exact left_kernel_mul_abs_le hq ht (hb t ht)
  simpa only [IntegrableOn] using hdom.mono hmeas hnorm

/-- The integral bound follows from comparison, with integrability proved
from the forcing estimate rather than assumed. -/
theorem abs_integral_left_kernel_mul_le {q p M x : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f (volume.restrict (Iic x)))
    (hb : ∀ t ∈ Iic x, |f t| ≤ M * Real.exp (p * t)) :
    |∫ t : ℝ in Iic x, Real.sinh (q * (x - t)) / q * f t| ≤
      M * Real.exp (p * x) / (p ^ 2 - q ^ 2) := by
  have hint := integrableOn_left_kernel_mul_of_bound hq hqp hM hf hb
  have hdom : IntegrableOn
      (fun t : ℝ => M * (Real.sinh (q * (x - t)) / q * Real.exp (p * t)))
      (Iic x) := by
    simpa only [IntegrableOn] using (integrableOn_left_kernel_exp hq hqp x).const_mul M
  calc
    |∫ t : ℝ in Iic x, Real.sinh (q * (x - t)) / q * f t| =
        ‖∫ t : ℝ in Iic x, Real.sinh (q * (x - t)) / q * f t‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ t : ℝ in Iic x, ‖Real.sinh (q * (x - t)) / q * f t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Iic x,
        M * (Real.sinh (q * (x - t)) / q * Real.exp (p * t)) := by
      apply setIntegral_mono_on hint.norm hdom measurableSet_Iic
      intro t ht
      rw [Real.norm_eq_abs]
      exact left_kernel_mul_abs_le hq ht (hb t ht)
    _ = M * Real.exp (p * x) / (p ^ 2 - q ^ 2) := by
      rw [integral_const_mul, integral_left_kernel_exp hq hqp]
      exact (mul_div_assoc _ _ _).symm

/-- Exponential factors preserve tail integrability when the combined decay
rate remains positive. This supports splitting the Green kernel into primitives. -/
theorem integrableOn_exp_mul_of_bound {p r M X : ℝ} {f : ℝ → ℝ}
    (hpr : 0 < p + r) (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f (volume.restrict (Iic X)))
    (hb : ∀ t ∈ Iic X, |f t| ≤ M * Real.exp (p * t)) :
    IntegrableOn (fun t : ℝ => Real.exp (r * t) * f t) (Iic X) := by
  have hdom := (integrableOn_exp_mul_Iic hpr X).const_mul M
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (r * t) * f t)
      (volume.restrict (Iic X)) := by
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (r * t))).aestronglyMeasurable.mul hf
  have hnorm : ∀ᵐ t ∂volume.restrict (Iic X),
      ‖Real.exp (r * t) * f t‖ ≤ ‖M * Real.exp ((p + r) * t)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (mul_nonneg hM (Real.exp_pos _).le)]
    calc
      Real.exp (r * t) * |f t| ≤ Real.exp (r * t) * (M * Real.exp (p * t)) :=
        mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le
      _ = M * Real.exp ((p + r) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  simpa only [IntegrableOn] using hdom.mono hmeas hnorm

/-- Split the Green kernel against an arbitrary forcing into its two
exponentially weighted primitives. -/
theorem left_kernel_mul_split {q : ℝ} (hq : 0 < q) (x t v : ℝ) :
    Real.sinh (q * (x - t)) / q * v =
      (Real.exp (q * x) * (Real.exp (-q * t) * v) -
        Real.exp (-q * x) * (Real.exp (q * t) * v)) / (2 * q) := by
  have hm : Real.exp (q * (x - t)) = Real.exp (q * x) * Real.exp (-q * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (-(q * (x - t))) = Real.exp (-q * x) * Real.exp (q * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, hm, hp]
  field_simp [ne_of_gt hq]

/-- Measurable forcing with the weighted bound has a continuous normalized
tail convolution on the entire source half-line. No values beyond `X` are
constrained, and no integrability premise is added. -/
theorem continuousOn_normalized_left_convolution {q p M X : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f (volume.restrict (Iic X)))
    (hb : ∀ t ∈ Iic X, |f t| ≤ M * Real.exp (p * t)) :
    ContinuousOn
      (fun x : ℝ => Real.exp (-q * x) *
        (∫ t : ℝ in Iic x, Real.sinh (q * (x - t)) / q * f t)) (Iic X) := by
  have hm : IntegrableOn (fun t : ℝ => Real.exp (-q * t) * f t) (Iic X) :=
    integrableOn_exp_mul_of_bound (by linarith : 0 < p + -q) hM hf hb
  have hp : IntegrableOn (fun t : ℝ => Real.exp (q * t) * f t) (Iic X) :=
    integrableOn_exp_mul_of_bound (by linarith : 0 < p + q) hM hf hb
  have hcm := hm.continuousOn_Iic_primitive_Iic
  have hcp := hp.continuousOn_Iic_primitive_Iic
  have hexpm : ContinuousOn (fun x : ℝ => Real.exp (-q * x)) (Iic X) := by fun_prop
  have hexpp : ContinuousOn (fun x : ℝ => Real.exp (q * x)) (Iic X) := by fun_prop
  apply (hexpm.mul (((hexpp.mul hcm).sub (hexpm.mul hcp)).div_const (2 * q))).congr
  intro x hx
  simp only [Pi.mul_apply, Pi.sub_apply]
  congr 1
  have hm' := (hm.mono_set (Iic_subset_Iic.mpr hx)).const_mul (Real.exp (q * x))
  have hp' := (hp.mono_set (Iic_subset_Iic.mpr hx)).const_mul (Real.exp (-q * x))
  simp_rw [left_kernel_mul_split hq]
  rw [integral_div, integral_sub hm' hp', integral_const_mul, integral_const_mul]

end GiantVortex.CHMO

end
