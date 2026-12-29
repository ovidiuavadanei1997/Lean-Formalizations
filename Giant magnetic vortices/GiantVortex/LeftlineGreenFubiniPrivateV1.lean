module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GiantVortex.LeftlineGreenCompanionPrivateV1

public section

open Set MeasureTheory

namespace GiantVortex.LeftlineMagneticGreenFubini

@[expose] def triangle (y : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ≤ p.2 ∧ p.2 ≤ y}

@[expose] noncomputable def triangleKernel (y : ℝ) (h : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (triangle y).indicator (fun p => h p.1)

theorem triangle_measurable (y : ℝ) : MeasurableSet (triangle y) := by
  exact (measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)

theorem triangleKernel_vertical (y t : ℝ) (h : ℝ → ℝ) :
    (fun s : ℝ => triangleKernel y h (t, s)) =
      (Icc t y).indicator (fun _ : ℝ => h t) := by
  rfl

theorem triangleKernel_vertical_integrable (y t : ℝ) (h : ℝ → ℝ) :
    Integrable (fun s : ℝ => triangleKernel y h (t, s)) := by
  rw [triangleKernel_vertical]
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact integrableOn_const (by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top)

theorem triangleKernel_vertical_norm_integral (y t : ℝ) (h : ℝ → ℝ) :
    (∫ s : ℝ, ‖triangleKernel y h (t, s)‖) =
      (Iic y).indicator (fun t : ℝ => |(y - t) * h t|) t := by
  have heq : (fun s : ℝ => ‖triangleKernel y h (t, s)‖) =
      (Icc t y).indicator (fun _ : ℝ => |h t|) := by
    funext s
    change ‖(Icc t y).indicator (fun _ : ℝ => h t) s‖ =
      (Icc t y).indicator (fun _ : ℝ => |h t|) s
    simp only [norm_indicator_eq_indicator_norm, Real.norm_eq_abs]
  rw [heq, integral_indicator_const (|h t|) measurableSet_Icc, smul_eq_mul]
  by_cases hty : t ≤ y
  · rw [indicator_of_mem (s := Iic y) hty, Real.volume_real_Icc_of_le hty, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hty)]
  · rw [indicator_of_notMem (s := Iic y) hty, Real.volume_real_Icc,
      max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hty))), zero_mul]

theorem triangleKernel_vertical_integral (y t : ℝ) (h : ℝ → ℝ) :
    (∫ s : ℝ, triangleKernel y h (t, s)) =
      (Iic y).indicator (fun t : ℝ => (y - t) * h t) t := by
  rw [triangleKernel_vertical, integral_indicator_const (h t) measurableSet_Icc,
    smul_eq_mul]
  by_cases hty : t ≤ y
  · rw [indicator_of_mem (s := Iic y) hty, Real.volume_real_Icc_of_le hty]
  · rw [indicator_of_notMem (s := Iic y) hty, Real.volume_real_Icc,
      max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hty))), zero_mul]

theorem triangleKernel_horizontal_integral (y s : ℝ) (h : ℝ → ℝ) :
    (∫ t : ℝ, triangleKernel y h (t, s)) =
      (Iic y).indicator (fun s : ℝ => ∫ t : ℝ in Iic s, h t) s := by
  by_cases hsy : s ≤ y
  · rw [indicator_of_mem (s := Iic y) hsy]
    have heq : (fun t : ℝ => triangleKernel y h (t, s)) = (Iic s).indicator h := by
      funext t
      simp only [triangleKernel, triangle, indicator_apply, mem_ofPred_eq,
        hsy, and_true, mem_Iic]
    rw [heq, integral_indicator measurableSet_Iic]
  · rw [indicator_of_notMem (s := Iic y) hsy]
    have heq : (fun t : ℝ => triangleKernel y h (t, s)) = fun _ : ℝ => 0 := by
      funext t
      simp only [triangleKernel, triangle, indicator_apply, mem_ofPred_eq,
        hsy, and_false, ite_false]
    rw [heq, integral_zero]

theorem triangleKernel_integrable
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b))
    {y : ℝ} (hy : y ≤ b) :
    Integrable (triangleKernel y h) (volume.prod volume) := by
  have hhy := hh.mono_set (Iic_subset_Iic.mpr hy)
  have hg : Integrable ((Iic y).indicator h) :=
    (integrable_indicator_iff measurableSet_Iic).mpr hhy
  have heq : triangleKernel y h =
      (triangle y).indicator (fun p : ℝ × ℝ => (Iic y).indicator h p.1) := by
    funext p
    by_cases hp : p ∈ triangle y
    · have hpy : p.1 ≤ y := le_trans hp.1 hp.2
      simp only [triangleKernel, indicator_of_mem (s := triangle y) hp,
        indicator_of_mem (s := Iic y) hpy]
    · simp only [triangleKernel, indicator_of_notMem (s := triangle y) hp]
  have hmeas : AEStronglyMeasurable (triangleKernel y h) (volume.prod volume) := by
    rw [heq]
    exact hg.aestronglyMeasurable.comp_fst.indicator (triangle_measurable y)
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun t => triangleKernel_vertical_integrable y t h)
  · have hk := LeftlineMagneticGreenCompanion.green_kernel_integrableOn hh hth hy
    have hnorm : Integrable ((Iic y).indicator (fun t : ℝ => |(y - t) * h t|)) :=
      (integrable_indicator_iff measurableSet_Iic).mpr hk.abs
    have heqnorm : (fun t : ℝ => ∫ s : ℝ, ‖triangleKernel y h (t, s)‖) =
        (Iic y).indicator (fun t : ℝ => |(y - t) * h t|) := by
      funext t
      exact triangleKernel_vertical_norm_integral y t h
    rw [heqnorm]
    exact hnorm

theorem triangular_forcing_integrableOn
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b))
    {y : ℝ} (hy : y ≤ b) :
    IntegrableOn (fun p : ℝ × ℝ => h p.1)
      {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ y}
      (volume.prod volume) := by
  exact (integrable_indicator_iff (triangle_measurable y)).mp
    (triangleKernel_integrable hh hth hy)

theorem cumulative_integrableOn
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b)) :
    IntegrableOn (fun s : ℝ => ∫ t : ℝ in Iic s, h t) (Iic b) := by
  have hk := triangleKernel_integrable hh hth le_rfl
  have houter := hk.integral_prod_right
  have heq : (fun s : ℝ => ∫ t : ℝ, triangleKernel b h (t, s)) =
      (Iic b).indicator (fun s : ℝ => ∫ t : ℝ in Iic s, h t) := by
    funext s
    exact triangleKernel_horizontal_integral b s h
  rw [heq] at houter
  exact (integrable_indicator_iff measurableSet_Iic).mp houter

theorem green_eq_integral_cumulative
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b))
    {y : ℝ} (hy : y ≤ b) :
    (∫ t : ℝ in Iic y, (y - t) * h t) =
      ∫ s : ℝ in Iic y, ∫ t : ℝ in Iic s, h t := by
  have hk := triangleKernel_integrable hh hth hy
  have hswap := integral_integral_swap
    (f := fun t s : ℝ => triangleKernel y h (t, s)) hk
  have hver : (∫ t : ℝ, ∫ s : ℝ, triangleKernel y h (t, s)) =
      ∫ t : ℝ in Iic y, (y - t) * h t := by
    have heq : (fun t : ℝ => ∫ s : ℝ, triangleKernel y h (t, s)) =
        (Iic y).indicator (fun t : ℝ => (y - t) * h t) := by
      funext t
      exact triangleKernel_vertical_integral y t h
    rw [heq, integral_indicator measurableSet_Iic]
  have hhor : (∫ s : ℝ, ∫ t : ℝ, triangleKernel y h (t, s)) =
      ∫ s : ℝ in Iic y, ∫ t : ℝ in Iic s, h t := by
    have heq : (fun s : ℝ => ∫ t : ℝ, triangleKernel y h (t, s)) =
        (Iic y).indicator (fun s : ℝ => ∫ t : ℝ in Iic s, h t) := by
      funext s
      exact triangleKernel_horizontal_integral y s h
    rw [heq, integral_indicator measurableSet_Iic]
  exact hver.symm.trans (hswap.trans hhor)

end GiantVortex.LeftlineMagneticGreenFubini

end
