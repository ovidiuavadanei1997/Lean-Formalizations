module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Lp control of the literal scalar reflection followed by zero extension. -/

public section
open Set MeasureTheory
open scoped ENNReal
namespace GiantVortex.IntervalCalculus

theorem memLp_reflected_zero_extension_Ici {f : ℝ → ℝ} {p : ℝ≥0∞} {R : ℝ}
    (hf : MemLp f p (volume.restrict (Icc 0 R))) :
    MemLp (fun η => if η < R then f (R - η) else 0) p (volume.restrict (Ici 0)) := by
  have hg : MemLp ((Ioc 0 R).indicator f) p volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
      restrict_Ioc_eq_restrict_Icc]
    exact hf
  have hcomp := hg.comp_measurePreserving (volume.measurePreserving_sub_left R)
  refine MemLp.ae_eq ?_ (hcomp.restrict (Ici 0))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with η hη
  change (Ioc 0 R).indicator f (R - η) = if η < R then f (R - η) else 0
  by_cases hηR : η < R
  · rw [ite_eq_left hηR, indicator_of_mem
      (show R - η ∈ Ioc 0 R from ⟨sub_pos.mpr hηR, sub_le_self R hη⟩)]
  · rw [ite_eq_right hηR, indicator_of_notMem
      (show R - η ∉ Ioc 0 R from fun h => hηR (sub_pos.mp h.1))]

theorem memLp_reflected_zero_extension_Icc {f : ℝ → ℝ} {p : ℝ≥0∞} {R M : ℝ}
    (hf : MemLp f p (volume.restrict (Icc 0 R))) :
    MemLp (fun η => if η < R then f (R - η) else 0) p (volume.restrict (Icc 0 M)) := by
  exact (memLp_reflected_zero_extension_Ici hf).mono_measure
    (Measure.restrict_mono_set volume Icc_subset_Ici_self)

end GiantVortex.IntervalCalculus
end
