module

public import GiantVortex.HalfLineSubtypeIntegral

/-! Affine transport of arbitrary functions on the closed half-line subtype.
The real-line extension used in the proof is local and is not a source definition. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.HalfLineSubtypeIntegral

theorem translated_mem_Ici (R Y : ℝ) (y : Ici Y) (u : Ici (R + (y : ℝ))) :
    (u : ℝ) - R ∈ Ici Y := by
  apply le_sub_iff_add_le.mpr
  calc
    Y + R = R + Y := add_comm Y R
    _ ≤ R + (y : ℝ) := by
      simpa only [add_comm R Y, add_comm R (y : ℝ)] using add_le_add_left y.property R
    _ ≤ (u : ℝ) := u.property

theorem integral_forward_affine (R Y : ℝ) (y : Ici Y) (f : Ici Y → ℝ) :
    (∫ s : Ici Y, (if (y : ℝ) ≤ (s : ℝ) then f s else 0)
      ∂Measure.comap (fun s : Ici Y => (s : ℝ)) volume) =
      ∫ u : Ici (R + (y : ℝ)), f ⟨(u : ℝ) - R, translated_mem_Ici R Y y u⟩
        ∂Measure.comap (fun u : Ici (R + (y : ℝ)) => (u : ℝ)) volume := by
  classical
  let F : ℝ → ℝ := fun t => if h : t ∈ Ici Y then f ⟨t, h⟩ else 0
  have hF (s : Ici Y) : F (s : ℝ) = f s := by
    simp only [F, dite_eq_left s.property]
  have hRF (u : Ici (R + (y : ℝ))) :
      F ((u : ℝ) - R) = f ⟨(u : ℝ) - R, translated_mem_Ici R Y y u⟩ := by
    simp only [F, dite_eq_left (translated_mem_Ici R Y y u)]
  have htr : (∫ t in Ici (y : ℝ), F t) =
      ∫ u in Ici (R + (y : ℝ)), F (u - R) := by
    simpa only [add_sub_cancel_left] using
      integral_translate_Ici R (y : ℝ) (fun u => F (u - R))
  have h := (integral_forward_eq_Ici Y y F).trans
    (htr.trans (integral_subtype_comap (μ := volume)
      (s := Ici (R + (y : ℝ))) measurableSet_Ici (fun u => F (u - R))).symm)
  simpa only [hF, hRF] using h

theorem integrable_forward_affine_iff (R Y : ℝ) (y : Ici Y) (f : Ici Y → ℝ) :
    Integrable (fun s : Ici Y => if (y : ℝ) ≤ (s : ℝ) then f s else 0)
      (Measure.comap (fun s : Ici Y => (s : ℝ)) volume) ↔
      Integrable (fun u : Ici (R + (y : ℝ)) =>
        f ⟨(u : ℝ) - R, translated_mem_Ici R Y y u⟩)
        (Measure.comap (fun u : Ici (R + (y : ℝ)) => (u : ℝ)) volume) := by
  classical
  let F : ℝ → ℝ := fun t => if h : t ∈ Ici Y then f ⟨t, h⟩ else 0
  have hF (s : Ici Y) : F (s : ℝ) = f s := by
    simp only [F, dite_eq_left s.property]
  have hRF (u : Ici (R + (y : ℝ))) :
      F ((u : ℝ) - R) = f ⟨(u : ℝ) - R, translated_mem_Ici R Y y u⟩ := by
    simp only [F, dite_eq_left (translated_mem_Ici R Y y u)]
  have htr : IntegrableOn F (Ici (y : ℝ)) ↔
      IntegrableOn (fun u => F (u - R)) (Ici (R + (y : ℝ))) := by
    simpa only [add_sub_cancel_left] using
      integrable_translate_Ici_iff R (y : ℝ) (fun u => F (u - R))
  have h := (integrable_forward_iff_Ici Y y F).trans
    (htr.trans (integrableOn_iff_comap_subtypeVal (μ := volume)
      (s := Ici (R + (y : ℝ))) (f := fun u => F (u - R)) measurableSet_Ici))
  simpa only [Function.comp_def, hF, hRF] using h

end GiantVortex.HalfLineSubtypeIntegral
end
