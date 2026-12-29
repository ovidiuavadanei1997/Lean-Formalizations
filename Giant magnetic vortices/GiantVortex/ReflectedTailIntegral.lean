module

public import GiantVortex.ReflectedZeroExtensionLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Reflection of a truncated physical interval into a zero-extended half-line tail. -/

public section
open Set MeasureTheory
open scoped ENNReal
namespace GiantVortex.IntervalCalculus

theorem reflected_tail_indicator_eq (f : ℝ → ℝ) (R M η : ℝ) :
    (Ici M).indicator (fun η => if η < R then f (R - η) else 0) η =
      (Ioc 0 (R - M)).indicator f (R - η) := by
  by_cases hM : M ≤ η
  · by_cases hR : η < R
    · simp only [indicator_of_mem (show η ∈ Ici M from hM), ite_eq_left hR,
        indicator_of_mem (show R - η ∈ Ioc 0 (R - M) from
          ⟨sub_pos.mpr hR, sub_le_sub_left hM R⟩)]
    · simp only [indicator_of_mem (show η ∈ Ici M from hM), ite_eq_right hR,
        indicator_of_notMem (show R - η ∉ Ioc 0 (R - M) from
          fun h => hR (sub_pos.mp h.1))]
  · simp only [indicator_of_notMem (show η ∉ Ici M from hM),
      indicator_of_notMem (show R - η ∉ Ioc 0 (R - M) from
        fun h => hM (by linarith only [h.2]))]

theorem memLp_reflected_zero_extension_tail {f : ℝ → ℝ} {p : ℝ≥0∞} {R M : ℝ}
    (hf : MemLp f p (volume.restrict (Ioc 0 (R - M)))) :
    MemLp (fun η => if η < R then f (R - η) else 0) p (volume.restrict (Ici M)) := by
  have hg : MemLp ((Ioc 0 (R - M)).indicator f) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hf
  exact (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).mp (by
    simpa only [Function.comp_def, ← reflected_tail_indicator_eq] using
      (hg.comp_measurePreserving (volume.measurePreserving_sub_left R)))

end GiantVortex.IntervalCalculus
end
