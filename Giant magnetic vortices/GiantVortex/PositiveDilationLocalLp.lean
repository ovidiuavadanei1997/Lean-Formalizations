module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Ordinary local-L2 covariance under positive dilation. These statements
transport only the given local L2 data, not radial admissibility or minima. -/

public section

open Set MeasureTheory

namespace GiantVortex.RadialScalingOrdinary

/-- A nonzero real dilation preserves global L2 membership. -/
theorem memLp_two_comp_div_volume
    (f : ℝ → ℝ) (t : ℝ) (ht : t ≠ 0) (hf : MemLp f 2 volume) :
    MemLp (fun r : ℝ => f (r / t)) 2 volume := by
  have hmap : Measure.map (fun r : ℝ => r / t) volume =
      ENNReal.ofReal |t| • volume := by
    simpa only [div_eq_mul_inv, inv_inv] using
      (Real.map_volume_mul_right (a := t⁻¹) (inv_ne_zero ht))
  have hmapLp : MemLp f 2 (Measure.map (fun r : ℝ => r / t) volume) := by
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hmapLp.comp_of_map (measurable_id.div_const t).aemeasurable

/-- Local L2 data on every positive compact interval survive a positive dilation. -/
theorem local_memLp_two_comp_div_pos
    (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hlocal : ∀ A B : ℝ, 0 < A → A ≤ B →
      MemLp f 2 (volume.restrict (Icc A B))) :
    ∀ A B : ℝ, 0 < A → A ≤ B →
      MemLp (fun r : ℝ => f (r / t)) 2 (volume.restrict (Icc A B)) := by
  intro A B hA hAB
  have hinterval : MemLp f 2 (volume.restrict (Icc (A / t) (B / t))) :=
    hlocal (A / t) (B / t) (div_pos hA ht)
      (div_le_div_of_nonneg_right hAB ht.le)
  have hindicator : MemLp ((Icc (A / t) (B / t)).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hinterval
  have hscaled := memLp_two_comp_div_volume
    ((Icc (A / t) (B / t)).indicator f) t ht.ne' hindicator
  have hfun :
      (fun r : ℝ => ((Icc (A / t) (B / t)).indicator f) (r / t)) =
        (Icc A B).indicator (fun r : ℝ => f (r / t)) := by
    funext r
    by_cases hr : r ∈ Icc A B
    · have hrt : r / t ∈ Icc (A / t) (B / t) :=
        ⟨(div_le_div_iff_of_pos_right ht).mpr hr.1,
          (div_le_div_iff_of_pos_right ht).mpr hr.2⟩
      simp only [indicator_of_mem hrt, indicator_of_mem hr]
    · have hrt : r / t ∉ Icc (A / t) (B / t) := by
        intro h
        apply hr
        exact ⟨(div_le_div_iff_of_pos_right ht).mp h.1,
          (div_le_div_iff_of_pos_right ht).mp h.2⟩
      simp only [indicator_of_notMem hrt, indicator_of_notMem hr]
  rw [hfun] at hscaled
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mp hscaled

/-- The derivative factor t-inverse also preserves the transported local L2 data. -/
theorem local_memLp_two_comp_div_div_const_pos
    (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hlocal : ∀ A B : ℝ, 0 < A → A ≤ B →
      MemLp f 2 (volume.restrict (Icc A B))) :
    ∀ A B : ℝ, 0 < A → A ≤ B →
      MemLp (fun r : ℝ => f (r / t) / t) 2 (volume.restrict (Icc A B)) := by
  intro A B hA hAB
  have hf := local_memLp_two_comp_div_pos f t ht hlocal A B hA hAB
  simpa only [div_eq_mul_inv] using hf.mul_const t⁻¹

end GiantVortex.RadialScalingOrdinary

end
