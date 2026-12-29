module

public import GiantVortex.WeberActualKernelProducer
import Mathlib.Tactic.Ring

/-!
# Exact physical scaling of the canonical literal kernel

The given actual value identity is on the WHOLE admitted physical ray. The
positive scale and X<=scale*Y produce actual image membership there. Both
positive profiles have actual finite inverse-square integrals before any
change of variables. The amplitude cancels exactly; the remaining Jacobian
is scale^-1. The causal zero region is retained, including inputs outside
the physical ray when their integration interval is empty.
-/

public section

open Real Set MeasureTheory

namespace GiantVortex.LeftlineKernelRescalingV1

open WeberActualModelKernel

/-- Genuine scaled-ray membership, positivity and finite inverse-square L1
are produced from the actual whole-carrier value formula, before scaling a
literal kernel integral. No ODE or pre-existing kernel estimate is required. -/
theorem positive_scaling_preparation {X Y scale amp : ℝ}
    (hscale : 0 < scale) (hamp : 0 < amp) (hXY : X ≤ scale * Y)
    (E : C(Iic (-X), ℝ)) (D : C(Iic (-Y), ℝ))
    (hE : ∀ z : Iic (-X), 0 < E z)
    (hform : ∀ y : Iic (-Y), D y = amp * E
      ⟨scale * (y : ℝ), by
        change scale * (y : ℝ) ≤ -X
        calc
          scale * (y : ℝ) ≤ scale * (-Y) := mul_le_mul_of_nonneg_left y.property hscale.le
          _ = -(scale * Y) := by ring
          _ ≤ -X := neg_le_neg hXY⟩) :
    (∀ y : Iic (-Y), 0 < D y) ∧
      (∀ s : ℝ, s ≤ -Y → clamp D s = amp * clamp E (scale * s)) ∧
      (∀ t x : ℝ,
        IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹) (Icc t x) ∧
        IntervalIntegrable (fun s : ℝ => (clamp D s ^ 2)⁻¹) volume t x ∧
        IntegrableOn (fun z : ℝ => (clamp E z ^ 2)⁻¹) (Icc (scale * t) (scale * x)) ∧
        IntervalIntegrable (fun z : ℝ => (clamp E z ^ 2)⁻¹) volume (scale * t) (scale * x) ∧
        IntervalIntegrable (fun s : ℝ => (clamp E (scale * s) ^ 2)⁻¹) volume t x) := by
  have hmap (s : ℝ) (hs : s ≤ -Y) : scale * s ≤ -X := by
    calc
      scale * s ≤ scale * (-Y) := mul_le_mul_of_nonneg_left hs hscale.le
      _ = -(scale * Y) := by ring
      _ ≤ -X := neg_le_neg hXY
  have hD : ∀ y : Iic (-Y), 0 < D y := by
    intro y
    rw [hform y]
    exact mul_pos hamp (hE _)
  have hclamp (s : ℝ) (hs : s ≤ -Y) : clamp D s = amp * clamp E (scale * s) := by
    rw [clamp_apply D hs, clamp_apply E (hmap s hs)]
    exact hform ⟨s, mem_Iic.mpr hs⟩
  have hcD := inverseSquare_continuous D hD
  have hcE := inverseSquare_continuous E hE
  have hm : Continuous (fun s : ℝ => scale * s) := continuous_const.mul continuous_id
  have hcEC : Continuous (fun s : ℝ => (clamp E (scale * s) ^ 2)⁻¹) := by
    apply (hcE.comp hm).congr
    intro s
    rfl
  refine ⟨hD, hclamp, ?_⟩
  intro t x
  exact ⟨hcD.integrableOn_Icc (μ := volume), hcD.intervalIntegrable (μ := volume) t x,
    hcE.integrableOn_Icc (μ := volume), hcE.intervalIntegrable (μ := volume) (scale * t) (scale * x),
    hcEC.intervalIntegrable (μ := volume) t x⟩

/-- Exact kernel scaling has NO amplitude factor. It holds for every real
input t when x lies on the admitted physical ray: the noncausal branch is
zero on both sides. The positive scale contributes precisely its inverse. -/
theorem kernel_eq_of_positive_scaling {X Y scale amp : ℝ}
    (hscale : 0 < scale) (hamp : 0 < amp) (hXY : X ≤ scale * Y)
    (E : C(Iic (-X), ℝ)) (D : C(Iic (-Y), ℝ))
    (hE : ∀ z : Iic (-X), 0 < E z)
    (hform : ∀ y : Iic (-Y), D y = amp * E
      ⟨scale * (y : ℝ), by
        change scale * (y : ℝ) ≤ -X
        calc
          scale * (y : ℝ) ≤ scale * (-Y) := mul_le_mul_of_nonneg_left y.property hscale.le
          _ = -(scale * Y) := by ring
          _ ≤ -X := neg_le_neg hXY⟩)
    {x t : ℝ} (hx : x ≤ -Y) :
    kernel D x t = scale⁻¹ * kernel E (scale * x) (scale * t) := by
  have hp := positive_scaling_preparation hscale hamp hXY E D hE hform
  by_cases htx : t ≤ x
  · obtain ⟨_hDIcc, hiD, _hEIcc, _hiE, hiComp⟩ := hp.2.2 t x
    have hpoint : ∀ s ∈ uIcc t x,
        (clamp D s ^ 2)⁻¹ = (amp ^ 2)⁻¹ * (clamp E (scale * s) ^ 2)⁻¹ := by
      intro s hs
      rw [uIcc_of_le htx] at hs
      rw [hp.2.1 s (hs.2.trans hx), mul_pow, mul_inv_rev]
      ring
    have hzero : (∫ s : ℝ in t..x,
        (clamp D s ^ 2)⁻¹ - (amp ^ 2)⁻¹ * (clamp E (scale * s) ^ 2)⁻¹) = 0 := by
      calc
        (∫ s : ℝ in t..x,
            (clamp D s ^ 2)⁻¹ - (amp ^ 2)⁻¹ * (clamp E (scale * s) ^ 2)⁻¹) =
            ∫ _s : ℝ in t..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          change (clamp D s ^ 2)⁻¹ - (amp ^ 2)⁻¹ * (clamp E (scale * s) ^ 2)⁻¹ = 0
          rw [hpoint s hs, sub_self]
        _ = 0 := intervalIntegral.integral_zero
    rw [intervalIntegral.integral_sub hiD (hiComp.const_mul _),
      intervalIntegral.integral_const_mul] at hzero
    have hID : (∫ s : ℝ in t..x, (clamp D s ^ 2)⁻¹) =
        (amp ^ 2)⁻¹ * ∫ s : ℝ in t..x, (clamp E (scale * s) ^ 2)⁻¹ := sub_eq_zero.mp hzero
    have hJac : (∫ s : ℝ in t..x, (clamp E (scale * s) ^ 2)⁻¹) =
        scale⁻¹ * ∫ z : ℝ in (scale * t)..(scale * x), (clamp E z ^ 2)⁻¹ := by
      simpa only [smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left (a := t) (b := x)
          (fun z : ℝ => (clamp E z ^ 2)⁻¹) hscale.ne'
    have hKD : kernel D x t = clamp D t ^ 2 * ∫ s : ℝ in t..x, (clamp D s ^ 2)⁻¹ := by
      simpa only [inv_pow] using kernel_eq_intervalIntegral D htx
    have hKE : kernel E (scale * x) (scale * t) = clamp E (scale * t) ^ 2 *
        ∫ z : ℝ in (scale * t)..(scale * x), (clamp E z ^ 2)⁻¹ := by
      simpa only [inv_pow] using
        kernel_eq_intervalIntegral E (mul_le_mul_of_nonneg_left htx hscale.le)
    rw [hKD, hp.2.1 t (htx.trans hx), hID, hJac, hKE]
    let I : ℝ := ∫ z : ℝ in (scale * t)..(scale * x), (clamp E z ^ 2)⁻¹
    change (amp * clamp E (scale * t)) ^ 2 * ((amp ^ 2)⁻¹ * (scale⁻¹ * I)) =
      scale⁻¹ * (clamp E (scale * t) ^ 2 * I)
    calc
      (amp * clamp E (scale * t)) ^ 2 * ((amp ^ 2)⁻¹ * (scale⁻¹ * I)) =
          (amp ^ 2 * (amp ^ 2)⁻¹) * (scale⁻¹ * (clamp E (scale * t) ^ 2 * I)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hamp.ne'), one_mul]
  · have hxt : x < t := lt_of_not_ge htx
    have hscaled : scale * x < scale * t := mul_lt_mul_of_pos_left hxt hscale
    rw [kernel_eq_zero_of_lt D hxt, kernel_eq_zero_of_lt E hscaled, mul_zero]

end GiantVortex.LeftlineKernelRescalingV1

end
