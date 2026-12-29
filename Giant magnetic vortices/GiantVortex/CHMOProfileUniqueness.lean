module

public import GiantVortex.CHMOReducedBVP
import GiantVortex.CHMOReducedUniqueness
import GiantVortex.CHMOScalarMonotonicity
import GiantVortex.CHMOIVP
import GiantVortex.CHMOGermTranslation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness of arbitrary raw CHMO BVP competitors

Reduced uniqueness aligns the actual four Cauchy data where each positive
gauge equals one. Original-field Cauchy uniqueness then gives a common
translation of both profiles. Zero affine gauge remainders eliminate that
translation. No germ representation or leading-coefficient premise restricts
the supplied classical BVP competitors.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.CHMOProfileUniqueness

private theorem exists_unique_gauge_one (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hAprime : ∀ x, 0 < deriv A x) (hAsecond : ∀ x, 0 ≤ deriv (deriv A) x)
    (hleft : Tendsto A atBot (𝓝 0)) : ∃! X : ℝ, A X = 1 := by
  have hmono : Monotone (deriv A) := monotone_of_deriv_nonneg hA.differentiable_deriv_two hAsecond
  let b : ℝ := max 0 ((1 - A 0) / deriv A 0)
  have hb0 : 0 ≤ b := le_max_left _ _
  have hbdiv : (1 - A 0) / deriv A 0 ≤ b := le_max_right _ _
  have hmul : 1 - A 0 ≤ deriv A 0 * b := by
    simpa only [mul_comm] using (div_le_iff₀ (hAprime 0)).mp hbdiv
  have hlower := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hA.continuous.continuousOn (hA.differentiable (by norm_num)).differentiableOn
    (fun x hx => hmono (interior_subset hx)) 0 le_rfl b hb0 hb0
  simp only [sub_zero] at hlower
  have hb : 1 ≤ A b := by linarith only [hmul, hlower]
  obtain ⟨a, ha⟩ := (hleft.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).exists
  obtain ⟨X, hX⟩ := mem_range_of_exists_le_of_exists_ge hA.continuous ⟨a, ha.le⟩ ⟨b, hb⟩
  refine ⟨X, hX, ?_⟩
  intro Y hY
  exact (strictMono_of_deriv_pos hAprime).injective (hY.trans hX.symm)

/-- Two arbitrary raw classical CHMO BVP competitors differ by one common
translation of both profiles. All qualitative signs and reduced-coordinate
properties are produced from the raw BVP data. -/
theorem raw_chmo_unique_mod_translation
    (κ : ℝ) (Ψ₁ A₁ Ψ₂ A₂ : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ₁ : ContDiff ℝ 2 Ψ₁) (hA₁ : ContDiff ℝ 2 A₁)
    (hΨ₂ : ContDiff ℝ 2 Ψ₂) (hA₂ : ContDiff ℝ 2 A₂)
    (hode₁ : ∀ X : ℝ,
      deriv (deriv Ψ₁) X = κ ^ 2 * Ψ₁ X * (Ψ₁ X ^ 2 - 1 + A₁ X ^ 2) ∧
      deriv (deriv A₁) X = Ψ₁ X ^ 2 * A₁ X)
    (hode₂ : ∀ X : ℝ,
      deriv (deriv Ψ₂) X = κ ^ 2 * Ψ₂ X * (Ψ₂ X ^ 2 - 1 + A₂ X ^ 2) ∧
      deriv (deriv A₂) X = Ψ₂ X ^ 2 * A₂ X)
    (hΨ₁left : Tendsto Ψ₁ atBot (𝓝 1)) (hΨ₁right : Tendsto Ψ₁ atTop (𝓝 0))
    (hA₁left : Tendsto A₁ atBot (𝓝 0))
    (hA₁right : Tendsto (deriv A₁) atTop (𝓝 (1 / Real.sqrt 2)))
    (hΨ₂left : Tendsto Ψ₂ atBot (𝓝 1)) (hΨ₂right : Tendsto Ψ₂ atTop (𝓝 0))
    (hA₂left : Tendsto A₂ atBot (𝓝 0))
    (hA₂right : Tendsto (deriv A₂) atTop (𝓝 (1 / Real.sqrt 2))) :
    ∃ s : ℝ, ∀ x : ℝ, Ψ₁ x = Ψ₂ (x + s) ∧ A₁ x = A₂ (x + s) := by
  obtain ⟨u₁, hu₁, hupos₁, huprime₁, husecond₁, huode₁, hu0₁, huTop₁, hId₁⟩ :=
    CHMOReducedBVP.exists_reduced_bvp_of_raw_chmo κ Ψ₁ A₁ hκ hΨ₁ hA₁ hode₁
      hΨ₁left hΨ₁right hA₁left hA₁right
  obtain ⟨u₂, hu₂, hupos₂, huprime₂, husecond₂, huode₂, hu0₂, huTop₂, hId₂⟩ :=
    CHMOReducedBVP.exists_reduced_bvp_of_raw_chmo κ Ψ₂ A₂ hκ hΨ₂ hA₂ hode₂
      hΨ₂left hΨ₂right hA₂left hA₂right
  have heq : EqOn u₁ u₂ (Ioi 0) := reduced_chmo_eqOn κ u₁ u₂ hκ hu₁ hu₂
    hupos₁ hupos₂ huprime₁ huprime₂ husecond₁ husecond₂ huode₁ huode₂ hu0₁ hu0₂ huTop₁ huTop₂
  have hnear : u₁ =ᶠ[𝓝 (1 : ℝ)] u₂ := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with R hR
    exact heq hR
  have huone : u₁ 1 = u₂ 1 := hnear.eq_of_nhds
  have hduone : deriv u₁ 1 = deriv u₂ 1 := hnear.deriv_eq
  have hdduone : deriv (deriv u₁) 1 = deriv (deriv u₂) 1 := hnear.deriv.deriv_eq
  have hh : 0 < 1 / Real.sqrt (2 : ℝ) := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs₁ := CHMOScalarMonotonicity.qualitative_properties_of_chmo κ (1 / Real.sqrt 2) Ψ₁ A₁
    hκ hh hΨ₁ hA₁ hode₁ hΨ₁left hΨ₁right hA₁left hA₁right
  have hs₂ := CHMOScalarMonotonicity.qualitative_properties_of_chmo κ (1 / Real.sqrt 2) Ψ₂ A₂
    hκ hh hΨ₂ hA₂ hode₂ hΨ₂left hΨ₂right hA₂left hA₂right
  obtain ⟨X₁, hAX₁, _⟩ := exists_unique_gauge_one A₁ hA₁
    (fun x => (hs₁ x).2.2.2.2.1) (fun x => (hs₁ x).2.2.2.2.2.le) hA₁left
  obtain ⟨X₂, hAX₂, _⟩ := exists_unique_gauge_one A₂ hA₂
    (fun x => (hs₂ x).2.2.2.2.1) (fun x => (hs₂ x).2.2.2.2.2.le) hA₂left
  have hcoord₁ := hId₁ X₁
  have hcoord₂ := hId₂ X₂
  simp only [hAX₁, one_pow, one_mul] at hcoord₁
  simp only [hAX₂, one_pow, one_mul] at hcoord₂
  have hpSq : deriv A₁ X₁ ^ 2 = deriv A₂ X₂ ^ 2 :=
    hcoord₁.1.symm.trans (huone.trans hcoord₂.1)
  have hp : deriv A₁ X₁ = deriv A₂ X₂ :=
    (sq_eq_sq₀ (hs₁ X₁).2.2.2.2.1.le (hs₂ X₂).2.2.2.2.1.le).mp hpSq
  have hψSq : Ψ₁ X₁ ^ 2 = Ψ₂ X₂ ^ 2 :=
    hcoord₁.2.1.symm.trans (hduone.trans hcoord₂.2.1)
  have hψ : Ψ₁ X₁ = Ψ₂ X₂ := (sq_eq_sq₀ (hs₁ X₁).1.le (hs₂ X₂).1.le).mp hψSq
  have hquot : Ψ₁ X₁ * deriv Ψ₁ X₁ / deriv A₁ X₁ =
      Ψ₂ X₂ * deriv Ψ₂ X₂ / deriv A₂ X₂ :=
    hcoord₁.2.2.symm.trans (hdduone.trans hcoord₂.2.2)
  rw [← hp, ← hψ] at hquot
  have hψprime : deriv Ψ₁ X₁ = deriv Ψ₂ X₂ :=
    mul_left_cancel₀ (ne_of_gt (hs₁ X₁).1)
      ((div_left_inj' (ne_of_gt (hs₁ X₁).2.2.2.2.1)).mp hquot)
  let s : ℝ := X₂ - X₁
  have htime : X₁ + s = X₂ := by dsimp only [s]; ring
  have hΨ₂s := CHMO.contDiff_translateProfile s hΨ₂
  have hA₂s := CHMO.contDiff_translateProfile s hA₂
  have hodes : ∀ x : ℝ,
      deriv (deriv (CHMO.translateProfile s Ψ₂)) x =
        κ ^ 2 * CHMO.translateProfile s Ψ₂ x *
          (CHMO.translateProfile s Ψ₂ x ^ 2 - 1 + CHMO.translateProfile s A₂ x ^ 2) ∧
      deriv (deriv (CHMO.translateProfile s A₂)) x =
        CHMO.translateProfile s Ψ₂ x ^ 2 * CHMO.translateProfile s A₂ x := by
    intro x
    simpa only [CHMO.second_deriv_translateProfile s hΨ₂,
      CHMO.second_deriv_translateProfile s hA₂, CHMO.translateProfile] using hode₂ (x + s)
  have hΨmatch : Ψ₁ X₁ = CHMO.translateProfile s Ψ₂ X₁ := by
    simpa only [CHMO.translateProfile, htime] using hψ
  have hAmatch : A₁ X₁ = CHMO.translateProfile s A₂ X₁ := by
    simpa only [CHMO.translateProfile, htime] using hAX₁.trans hAX₂.symm
  have hdΨmatch : deriv Ψ₁ X₁ = deriv (CHMO.translateProfile s Ψ₂) X₁ := by
    rw [CHMO.deriv_translateProfile s (hΨ₂.differentiable (by norm_num)), htime]
    exact hψprime
  have hdAmatch : deriv A₁ X₁ = deriv (CHMO.translateProfile s A₂) X₁ := by
    rw [CHMO.deriv_translateProfile s (hA₂.differentiable (by norm_num)), htime]
    exact hp
  have hprofiles := CHMOIVP.profiles_unique_of_same_cauchy_data κ Ψ₁ A₁
    (CHMO.translateProfile s Ψ₂) (CHMO.translateProfile s A₂) X₁
    hΨ₁ hA₁ hΨ₂s hA₂s hode₁ hodes hΨmatch hdΨmatch hAmatch hdAmatch
  refine ⟨s, fun x => ?_⟩
  simpa only [CHMO.translateProfile] using
    And.intro (congrFun hprofiles.1 x) (congrFun hprofiles.2 x)

/-- The actual zero affine remainders force the common translation to be
zero, giving uniqueness for arbitrary normalized raw BVP competitors. -/
theorem raw_chmo_unique_zero_affine
    (κ : ℝ) (Ψ₁ A₁ Ψ₂ A₂ : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ₁ : ContDiff ℝ 2 Ψ₁) (hA₁ : ContDiff ℝ 2 A₁)
    (hΨ₂ : ContDiff ℝ 2 Ψ₂) (hA₂ : ContDiff ℝ 2 A₂)
    (hode₁ : ∀ X : ℝ,
      deriv (deriv Ψ₁) X = κ ^ 2 * Ψ₁ X * (Ψ₁ X ^ 2 - 1 + A₁ X ^ 2) ∧
      deriv (deriv A₁) X = Ψ₁ X ^ 2 * A₁ X)
    (hode₂ : ∀ X : ℝ,
      deriv (deriv Ψ₂) X = κ ^ 2 * Ψ₂ X * (Ψ₂ X ^ 2 - 1 + A₂ X ^ 2) ∧
      deriv (deriv A₂) X = Ψ₂ X ^ 2 * A₂ X)
    (hΨ₁left : Tendsto Ψ₁ atBot (𝓝 1)) (hΨ₁right : Tendsto Ψ₁ atTop (𝓝 0))
    (hA₁left : Tendsto A₁ atBot (𝓝 0))
    (hA₁right : Tendsto (deriv A₁) atTop (𝓝 (1 / Real.sqrt 2)))
    (hΨ₂left : Tendsto Ψ₂ atBot (𝓝 1)) (hΨ₂right : Tendsto Ψ₂ atTop (𝓝 0))
    (hA₂left : Tendsto A₂ atBot (𝓝 0))
    (hA₂right : Tendsto (deriv A₂) atTop (𝓝 (1 / Real.sqrt 2)))
    (haff₁ : Tendsto (fun x : ℝ => A₁ x - x / Real.sqrt 2) atTop (𝓝 0))
    (haff₂ : Tendsto (fun x : ℝ => A₂ x - x / Real.sqrt 2) atTop (𝓝 0)) :
    Ψ₁ = Ψ₂ ∧ A₁ = A₂ := by
  obtain ⟨s, hshift⟩ := raw_chmo_unique_mod_translation κ Ψ₁ A₁ Ψ₂ A₂ hκ
    hΨ₁ hA₁ hΨ₂ hA₂ hode₁ hode₂ hΨ₁left hΨ₁right hA₁left hA₁right
    hΨ₂left hΨ₂right hA₂left hA₂right
  have htranslation : Tendsto (fun x : ℝ => x + s) atTop atTop :=
    tendsto_atTop_add_const_right atTop s tendsto_id
  have hlim := haff₁.sub (haff₂.comp htranslation)
  have heq : (fun x : ℝ => (A₁ x - x / Real.sqrt 2) -
      (A₂ (x + s) - (x + s) / Real.sqrt 2)) = (fun _ : ℝ => s / Real.sqrt 2) := by
    funext x
    rw [(hshift x).2]
    ring
  have hconst : Tendsto (fun _ : ℝ => s / Real.sqrt 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, heq] using hlim
  have hsz : s / Real.sqrt 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  have hs : s = 0 := (div_eq_zero_iff.mp hsz).resolve_right
    (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  constructor
  · funext x
    simpa only [hs, add_zero] using (hshift x).1
  · funext x
    simpa only [hs, add_zero] using (hshift x).2

end GiantVortex.CHMOProfileUniqueness

end
