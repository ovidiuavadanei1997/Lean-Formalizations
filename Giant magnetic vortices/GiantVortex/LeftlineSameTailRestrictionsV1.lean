module

public import GiantVortex.WeberActualRestrictions

/-! Joint continuity, actual normalization and actual Green data survive
literal restriction of the SAME chosen maps to a smaller closed tail. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.SourceTailDataAssembly

open WeberActualModelKernel

theorem restrict_family_joint_continuous {A : Type*} [TopologicalSpace A]
    {b c : ℝ} (hbc : b ≤ c) (F : A → C(Iic c, ℝ))
    (hF : Continuous (fun z : A × Iic c => F z.1 z.2)) :
    Continuous (fun z : A × Iic b => restrictContinuous hbc (F z.1) z.2) := by
  let e : Iic b → Iic c := fun x => ⟨x.val, x.property.trans hbc⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  exact hF.comp (continuous_fst.prodMk (he.comp continuous_snd))

theorem restrict_normalization {b c L : ℝ} (hbc : b ≤ c)
    (f : C(Iic c, ℝ)) (w : ℝ → ℝ)
    (hf : Tendsto (fun x : Iic c => f x / w x.val)
      (comap (fun x : Iic c => x.val) atBot) (𝓝 L)) :
    Tendsto (fun x : Iic b => restrictContinuous hbc f x / w x.val)
      (comap (fun x : Iic b => x.val) atBot) (𝓝 L) := by
  let e : Iic b → Iic c := fun x => ⟨x.val, x.property.trans hbc⟩
  have he : Tendsto e (comap (fun x : Iic b => x.val) atBot)
      (comap (fun x : Iic c => x.val) atBot) :=
    tendsto_comap_iff.mpr tendsto_comap
  exact hf.comp he

theorem restrict_actual_green_weights {b c : ℝ} (hbc : b ≤ c)
    (h p p1 : C(Iic c, ℝ))
    (hh : IntegrableOn (clamp h) (Iic c))
    (hth : IntegrableOn (fun t : ℝ => t * clamp h t) (Iic c))
    (hp : ∀ x : Iic c, p x = ∫ t : ℝ in Iic x.val, (x.val - t) * clamp h t)
    (hp1 : ∀ x : Iic c, p1 x = ∫ t : ℝ in Iic x.val, clamp h t) :
    IntegrableOn (clamp (restrictContinuous hbc h)) (Iic b) ∧
      IntegrableOn (fun t : ℝ => t * clamp (restrictContinuous hbc h) t) (Iic b) ∧
      ∀ x : Iic b,
        restrictContinuous hbc p x =
          (∫ t : ℝ in Iic x.val, (x.val - t) * clamp (restrictContinuous hbc h) t) ∧
        restrictContinuous hbc p1 x =
          (∫ t : ℝ in Iic x.val, clamp (restrictContinuous hbc h) t) := by
  have hi : IntegrableOn (clamp (restrictContinuous hbc h)) (Iic b) := by
    apply (hh.mono_set (Iic_subset_Iic.mpr hbc)).congr_fun ?_ measurableSet_Iic
    intro t ht
    exact (clamp_restrictContinuous_eq hbc h ht).symm
  have hti : IntegrableOn (fun t : ℝ => t * clamp (restrictContinuous hbc h) t) (Iic b) := by
    apply (hth.mono_set (Iic_subset_Iic.mpr hbc)).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [clamp_restrictContinuous_eq hbc h ht]
  refine ⟨hi, hti, ?_⟩
  intro x
  constructor
  · calc
      restrictContinuous hbc p x =
          (∫ t : ℝ in Iic x.val, (x.val - t) * clamp h t) :=
        hp ⟨x.val, x.property.trans hbc⟩
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        dsimp only
        rw [clamp_restrictContinuous_eq hbc h (ht.trans x.property)]
  · calc
      restrictContinuous hbc p1 x = (∫ t : ℝ in Iic x.val, clamp h t) :=
        hp1 ⟨x.val, x.property.trans hbc⟩
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        rw [clamp_restrictContinuous_eq hbc h (ht.trans x.property)]

end GiantVortex.SourceTailDataAssembly

end
