module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Explicit subtype/comap and translation formulas for forward half-line integrals. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.HalfLineSubtypeIntegral

theorem integral_forward_eq_Ici (Y : ℝ) (y : Ici Y) (f : ℝ → ℝ) :
    (∫ s : Ici Y, (if (y : ℝ) ≤ (s : ℝ) then f (s : ℝ) else 0)
      ∂Measure.comap (fun s : Ici Y => (s : ℝ)) volume) =
      ∫ t in Ici (y : ℝ), f t := by
  change (∫ s : Ici Y, (Ici (y : ℝ)).indicator f (s : ℝ)
    ∂Measure.comap (fun s : Ici Y => (s : ℝ)) volume) = _
  rw [integral_subtype_comap measurableSet_Ici, setIntegral_indicator measurableSet_Ici]
  rw [inter_eq_right.mpr (Ici_subset_Ici.mpr y.property)]

theorem integrable_forward_iff_Ici (Y : ℝ) (y : Ici Y) (f : ℝ → ℝ) :
    Integrable (fun s : Ici Y => if (y : ℝ) ≤ (s : ℝ) then f (s : ℝ) else 0)
      (Measure.comap (fun s : Ici Y => (s : ℝ)) volume) ↔
      IntegrableOn f (Ici (y : ℝ)) := by
  change Integrable ((Ici (y : ℝ)).indicator f ∘ (fun s : Ici Y => (s : ℝ)))
    (Measure.comap (fun s : Ici Y => (s : ℝ)) volume) ↔ _
  rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ici,
    integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,
    inter_eq_left.mpr (Ici_subset_Ici.mpr y.property)]

theorem integral_forward_eq_Ioi (Y : ℝ) (y : Ici Y) (f : ℝ → ℝ) :
    (∫ s : Ici Y, (if (y : ℝ) ≤ (s : ℝ) then f (s : ℝ) else 0)
      ∂Measure.comap (fun s : Ici Y => (s : ℝ)) volume) =
      ∫ t in Ioi (y : ℝ), f t := by
  rw [integral_forward_eq_Ici, integral_Ici_eq_integral_Ioi]

theorem integrable_forward_iff_Ioi (Y : ℝ) (y : Ici Y) (f : ℝ → ℝ) :
    Integrable (fun s : Ici Y => if (y : ℝ) ≤ (s : ℝ) then f (s : ℝ) else 0)
      (Measure.comap (fun s : Ici Y => (s : ℝ)) volume) ↔
      IntegrableOn f (Ioi (y : ℝ)) := by
  rw [integrable_forward_iff_Ici, integrableOn_Ici_iff_integrableOn_Ioi]

theorem integral_translate_Ici (R y : ℝ) (f : ℝ → ℝ) :
    (∫ t in Ici y, f (R + t)) = ∫ u in Ici (R + y), f u := by
  calc
    (∫ t in Ici y, f (R + t)) =
        ∫ t : ℝ, (Ici (R + y)).indicator f (R + t) := by
      rw [← integral_indicator measurableSet_Ici]
      congr 1
      funext t
      simp only [Set.indicator, mem_Ici, add_le_add_iff_left]
    _ = ∫ u in Ici (R + y), f u :=
      (integral_add_left_eq_self ((Ici (R + y)).indicator f) R).trans
        (integral_indicator measurableSet_Ici)

theorem integrable_translate_Ici_iff (R y : ℝ) (f : ℝ → ℝ) :
    IntegrableOn (fun t : ℝ => f (R + t)) (Ici y) ↔
      IntegrableOn f (Ici (R + y)) := by
  have hpre : (fun t : ℝ => R + t) ⁻¹' Ici (R + y) = Ici y := by
    ext t
    simp only [mem_preimage, mem_Ici, add_le_add_iff_left]
  simpa only [Function.comp_def, hpre] using
    (measurePreserving_add_left (volume : Measure ℝ) R).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft R).measurableEmbedding (f := f) (s := Ici (R + y))

theorem integral_translate_Ioi (R y : ℝ) (f : ℝ → ℝ) :
    (∫ t in Ioi y, f (R + t)) = ∫ u in Ioi (R + y), f u := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi,
    integral_translate_Ici]

theorem integrable_translate_Ioi_iff (R y : ℝ) (f : ℝ → ℝ) :
    IntegrableOn (fun t : ℝ => f (R + t)) (Ioi y) ↔
      IntegrableOn f (Ioi (R + y)) := by
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, ← integrableOn_Ici_iff_integrableOn_Ioi,
    integrable_translate_Ici_iff]

end GiantVortex.HalfLineSubtypeIntegral
end
