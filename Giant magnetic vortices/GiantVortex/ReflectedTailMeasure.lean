module

public import GiantVortex.ReflectedTailIntegral

/-! Exact integral preservation for the zero-extended scalar tail. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalCalculus

theorem integral_reflected_zero_extension_tail (f : ℝ → ℝ) (R M : ℝ) :
    (∫ η in Ici M, if η < R then f (R - η) else 0) =
      ∫ r in Ioc (0 : ℝ) (R - M), f r := by
  rw [← integral_indicator measurableSet_Ici]
  simp_rw [reflected_tail_indicator_eq]
  exact ((volume.measurePreserving_sub_left R).integral_comp
    (MeasurableEquiv.subLeft R).measurableEmbedding _).trans (integral_indicator measurableSet_Ioc)

end GiantVortex.IntervalCalculus
end
