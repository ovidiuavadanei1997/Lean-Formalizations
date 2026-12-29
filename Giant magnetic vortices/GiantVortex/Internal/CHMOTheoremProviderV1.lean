module

public import GiantVortex.Frozen.CHMOSolutionV1
import GiantVortex.CHMOGlobalExistence
import GiantVortex.CHMOProfileUniqueness
import GiantVortex.CHMOScalarMonotonicity
import GiantVortex.CHMOGermTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Assembly of the literal raw CHMO source theorem. Existence supplies one
actual same pair; uniqueness and qualitative conclusions apply to every raw
classical BVP competitor. No canonical CHMO object is selected. -/

public section

open Filter
open scoped Topology

namespace GiantVortex.Internal

theorem chmo_transition_layer_v1 :
    ∀ κ : Set.Ioo (0 : ℝ) (Real.sqrt 2),
      (∃ U : (ℝ → ℝ) × (ℝ → ℝ), CHMOSolution κ U) ∧
      (∀ U V : (ℝ → ℝ) × (ℝ → ℝ),
        CHMOSolution κ U → CHMOSolution κ V →
          ∃ s : ℝ, ∀ X : ℝ,
            U.1 X = V.1 (X + s) ∧ U.2 X = V.2 (X + s)) ∧
      (∀ c : ℝ, ∃! U : (ℝ → ℝ) × (ℝ → ℝ),
        CHMOSolution κ U ∧
          Tendsto (fun X : ℝ => U.2 X - X / Real.sqrt 2) atTop (𝓝 c)) ∧
      (∀ U : (ℝ → ℝ) × (ℝ → ℝ), CHMOSolution κ U →
        ∀ X : ℝ,
          0 < U.1 X ∧ U.1 X < 1 ∧ deriv U.1 X < 0 ∧
            0 < U.2 X ∧ 0 < deriv U.2 X ∧ 0 < deriv (deriv U.2) X) := by
  intro κ
  have hroot : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmod : ∀ U V : (ℝ → ℝ) × (ℝ → ℝ),
      CHMOSolution κ U → CHMOSolution κ V →
        ∃ s : ℝ, ∀ X : ℝ,
          U.1 X = V.1 (X + s) ∧ U.2 X = V.2 (X + s) := by
    intro U V hU hV
    rcases hU with ⟨hΨU, hAU, hodeΨU, hodeAU, hΨUl, hAUl, hΨUr, hAUr⟩
    rcases hV with ⟨hΨV, hAV, hodeΨV, hodeAV, hΨVl, hAVl, hΨVr, hAVr⟩
    exact CHMOProfileUniqueness.raw_chmo_unique_mod_translation
      (κ : ℝ) U.1 U.2 V.1 V.2 κ.property.1 hΨU hAU hΨV hAV
      (fun X => ⟨hodeΨU X, hodeAU X⟩) (fun X => ⟨hodeΨV X, hodeAV X⟩)
      hΨUl hΨUr hAUl hAUr hΨVl hΨVr hAVl hAVr
  obtain ⟨Ψ, A, hΨ, hA, hode, hΨl, hAl, hΨr, hAr, haff, _⟩ :=
    CHMO.exists_normalized_chmo (κ : ℝ) κ.property.1 κ.property.2
  have hbase : CHMOSolution κ (Ψ, A) :=
    ⟨hΨ, hA, (fun X => (hode X).1), (fun X => (hode X).2),
      hΨl, hAl, hΨr, hAr⟩
  refine ⟨⟨(Ψ, A), hbase⟩, hmod, ?_, ?_⟩
  · intro c
    let t : ℝ := Real.sqrt 2 * c
    let U : (ℝ → ℝ) × (ℝ → ℝ) :=
      (CHMO.translateProfile t Ψ, CHMO.translateProfile t A)
    have htbot : Tendsto (fun X : ℝ => X + t) atBot atBot :=
      tendsto_atBot_add_const_right atBot t tendsto_id
    have httop : Tendsto (fun X : ℝ => X + t) atTop atTop :=
      tendsto_atTop_add_const_right atTop t tendsto_id
    have hAd := hA.differentiable (by norm_num)
    have hU : CHMOSolution κ U := by
      refine ⟨CHMO.contDiff_translateProfile t hΨ,
        CHMO.contDiff_translateProfile t hA, ?_, ?_,
        hΨl.comp htbot, hAl.comp htbot, hΨr.comp httop, ?_⟩
      · intro X
        simpa only [U, CHMO.second_deriv_translateProfile t hΨ,
          CHMO.translateProfile] using (hode (X + t)).1
      · intro X
        simpa only [U, CHMO.second_deriv_translateProfile t hA,
          CHMO.translateProfile] using (hode (X + t)).2
      · have hd : deriv (CHMO.translateProfile t A) = fun X => deriv A (X + t) :=
          funext (fun X => CHMO.deriv_translateProfile t hAd X)
        change Tendsto (deriv (CHMO.translateProfile t A)) atTop (𝓝 (1 / Real.sqrt 2))
        rw [hd]
        exact hAr.comp httop
    have hUaff : Tendsto (fun X : ℝ => U.2 X - X / Real.sqrt 2) atTop (𝓝 c) := by
      have h := (haff.comp httop).add_const (t / Real.sqrt 2)
      have hvalue : 0 + t / Real.sqrt 2 = c := by
        dsimp only [t]
        field_simp [ne_of_gt hroot]
        simp
      rw [hvalue] at h
      convert h using 1
      funext X
      dsimp only [U, CHMO.translateProfile, Function.comp_def]
      ring
    refine ⟨U, ⟨hU, hUaff⟩, ?_⟩
    intro V hV
    obtain ⟨s, hs⟩ := hmod V U hV.1 hU
    have htranslation : Tendsto (fun X : ℝ => X + s) atTop atTop :=
      tendsto_atTop_add_const_right atTop s tendsto_id
    have hlim := hV.2.sub (hUaff.comp htranslation)
    have heq : (fun X : ℝ => (V.2 X - X / Real.sqrt 2) -
        (U.2 (X + s) - (X + s) / Real.sqrt 2)) =
        (fun _ : ℝ => s / Real.sqrt 2) := by
      funext X
      rw [(hs X).2]
      ring
    have hconst : Tendsto (fun _ : ℝ => s / Real.sqrt 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, heq] using hlim
    have hsz : s / Real.sqrt 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    have hs0 : s = 0 := (div_eq_zero_iff.mp hsz).resolve_right (ne_of_gt hroot)
    apply Prod.ext
    · funext X
      simpa only [hs0, add_zero] using (hs X).1
    · funext X
      simpa only [hs0, add_zero] using (hs X).2
  · intro U hU
    rcases hU with ⟨hΨU, hAU, hodeΨU, hodeAU, hΨUl, hAUl, hΨUr, hAUr⟩
    exact CHMOScalarMonotonicity.qualitative_properties_of_chmo
      (κ : ℝ) (1 / Real.sqrt 2) U.1 U.2 κ.property.1 (one_div_pos.mpr hroot)
      hΨU hAU (fun X => ⟨hodeΨU X, hodeAU X⟩) hΨUl hΨUr hAUl hAUr

end GiantVortex.Internal

end
