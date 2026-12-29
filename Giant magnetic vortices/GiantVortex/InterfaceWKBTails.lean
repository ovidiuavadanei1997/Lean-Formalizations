module

public import GiantVortex.InterfaceWKBDefect
public import GiantVortex.CubicTailIntegrals

/-! The manuscript's limiting defect tail for the actual canonical interface. -/

public section
open Set Real MeasureTheory
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_defect_tail (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J, ∀ L : ℝ, 2 ≤ L →
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let E := fun t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
        (3 / 4 : ℝ) * (derivWithin p (Ici L) t) ^ 2 / p t ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) t / p t
      ContinuousOn E (Ici L) ∧ ∀ M : ℝ, L ≤ M →
        IntegrableOn (fun t => |E t| / p t) (Ici M) ∧
        0 ≤ (∫ t : ℝ in Ici M, |E t| / p t) ∧
        (∫ t : ℝ in Ici M, |E t| / p t) ≤ C / (2 * M ^ 2) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_defect_bound J hJ
  refine ⟨C, hC, fun β hβ L hL => ⟨(hb β hβ L hL).1, fun M hM => ?_⟩⟩
  exact
    let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
    let E := fun t => (β : ℝ) * (interfaceOrbit β).1 (-t) ^ 2 -
      (3 / 4 : ℝ) * (derivWithin p (Ici L) t) ^ 2 / p t ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) t / p t
    let hp := limiting_momentum_properties β hL
    let hM₀ : 0 < M := zero_lt_two.trans_le (hL.trans hM)
    let hpos : ∀ t ∈ Ici M, 0 < p t := fun t ht => (hp.2 t (hM.trans ht)).1
    let hnonneg : ∀ t ∈ Ici M, 0 ≤ |E t| / p t :=
      fun t ht => div_nonneg (abs_nonneg _) (hpos t ht).le
    let hmajor : ∀ t ∈ Ici M, ‖|E t| / p t‖ ≤ C / t ^ 3 := fun t ht => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg t ht)] using
        (show |E t| / p t ≤ C / t ^ 3 from (hb β hβ L hL).2 t (hM.trans ht))
    let hcont : ContinuousOn (fun t => |E t| / p t) (Ici M) :=
      (((hb β hβ L hL).1.abs).mono (Ici_subset_Ici.mpr hM)).div
        (hp.1.continuousOn.mono (Ici_subset_Ici.mpr hM)) (fun t ht => (hpos t ht).ne')
    ⟨CubicTailIntegrals.integrableOn_of_norm_le_cube hM₀ hcont hmajor,
      integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ici).mono (fun t ht => hnonneg t ht)),
      (le_abs_self _).trans (CubicTailIntegrals.abs_integral_Ici_le_cube hM₀ hmajor)⟩

end GiantVortex.InterfaceWKB
end
