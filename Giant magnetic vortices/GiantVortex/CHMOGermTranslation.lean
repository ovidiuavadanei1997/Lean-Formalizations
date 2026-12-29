module

public import GiantVortex.CHMOLeftGerm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual translations and normalization of classical left germs

A common translation changes the two actual leading coefficients by their
exponential weights. A negative scalar coefficient can therefore be
normalized to −1 without selecting any new solution or assuming uniqueness.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace GiantVortex.CHMO

/-- A literal common translation, with the original function as input. -/
@[expose] noncomputable def translateProfile (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + t)

theorem contDiff_translateProfile (t : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (translateProfile t f) :=
  hf.comp (contDiff_id.add contDiff_const)

theorem deriv_translateProfile (t : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (translateProfile t f) x = deriv f (x + t) := by
  have h := ((hf (x + t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)).deriv
  unfold translateProfile
  simpa only [Function.comp_def, id_eq, mul_one] using h

theorem second_deriv_translateProfile (t : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (translateProfile t f)) x = deriv (deriv f) (x + t) := by
  have hd : deriv (translateProfile t f) = translateProfile t (deriv f) :=
    funext fun y => deriv_translateProfile t (hf.differentiable (by norm_num)) y
  rw [hd]
  exact deriv_translateProfile t hf.differentiable_deriv_two x

private theorem tendsto_translation_atBot (t : ℝ) :
    Tendsto (fun x : ℝ => x + t) atBot atBot :=
  tendsto_atBot_add_const_right atBot t tendsto_id

/-- The normalized translated limit is derived from the original limit and
the exact exponential addition formula. No asymptotic remainder is
differentiated. -/
theorem tendsto_normalized_translate {f : ℝ → ℝ} {q L : ℝ}
    (hf : Tendsto (fun x => f x / Real.exp (q * x)) atBot (𝓝 L)) (t : ℝ) :
    Tendsto (fun x => translateProfile t f x / Real.exp (q * x)) atBot
      (𝓝 (L * Real.exp (q * t))) := by
  have h := (hf.comp (tendsto_translation_atBot t)).mul_const (Real.exp (q * t))
  convert h using 1
  funext x
  dsimp only [translateProfile, Function.comp_def]
  rw [mul_add, Real.exp_add]
  field_simp [Real.exp_ne_zero (q * x), Real.exp_ne_zero (q * t)]

/-- Translation preserves the actual local equations and all six left
limits, changing only the cutoff and its two leading coefficients. -/
theorem IsLeftGerm.translate {κ X F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α F G Ψ A) (t : ℝ) :
    IsLeftGerm κ (X - t) α (F * Real.exp ((α : ℝ) * t)) (G * Real.exp t)
      (translateProfile t Ψ) (translateProfile t A) := by
  have hΨd := hg.psi_regular.differentiable (by norm_num)
  have hAd := hg.gauge_regular.differentiable (by norm_num)
  refine {
    psi_regular := contDiff_translateProfile t hg.psi_regular
    gauge_regular := contDiff_translateProfile t hg.gauge_regular
    equations := ?_
    psi_left := ?_
    gauge_left := ?_
    scalar_leading := ?_
    scalar_derivative_leading := ?_
    gauge_leading := ?_
    gauge_derivative_leading := ?_ }
  · intro x hx
    have he := hg.equations (x + t) (by linarith only [hx])
    simpa only [second_deriv_translateProfile t hg.psi_regular,
      second_deriv_translateProfile t hg.gauge_regular, translateProfile] using he
  · exact hg.psi_left.comp (tendsto_translation_atBot t)
  · exact hg.gauge_left.comp (tendsto_translation_atBot t)
  · simpa only [translateProfile] using tendsto_normalized_translate hg.scalar_leading t
  · have h := tendsto_normalized_translate hg.scalar_derivative_leading t
    simp_rw [translateProfile] at h
    simp_rw [deriv_translateProfile t hΨd]
    convert h using 1
    congr 1
    ring
  · simpa only [one_mul] using tendsto_normalized_translate (q := 1)
      (by simpa only [one_mul] using hg.gauge_leading) t
  · have h := tendsto_normalized_translate (q := 1)
      (by simpa only [one_mul] using hg.gauge_derivative_leading) t
    simp only [one_mul, translateProfile] at h
    simp_rw [deriv_translateProfile t hAd]
    exact h

/-- The literal shift that normalizes a negative scalar coefficient. -/
@[expose] noncomputable def normalizingTranslation (α : Ioo (0 : ℝ) 2) (F : ℝ) : ℝ :=
  -Real.log (-F) / (α : ℝ)

theorem normalizingTranslation_coefficient (α : Ioo (0 : ℝ) 2) {F : ℝ} (hF : F < 0) :
    F * Real.exp ((α : ℝ) * normalizingTranslation α F) = -1 := by
  have he : (α : ℝ) * normalizingTranslation α F = -Real.log (-F) := by
    unfold normalizingTranslation
    exact mul_div_cancel₀ _ (ne_of_gt α.property.1)
  rw [he, Real.exp_neg, Real.exp_log (neg_pos.mpr hF)]
  field_simp [ne_of_lt hF]

/-- The same actual pair, translated by the proved explicit shift, has
normalized scalar coefficient −1. No new existence input is introduced. -/
theorem IsLeftGerm.normalize_negative_scalar {κ X F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α F G Ψ A) (hF : F < 0) :
    IsLeftGerm κ (X - normalizingTranslation α F) α (-1)
      (G * Real.exp (normalizingTranslation α F))
      (translateProfile (normalizingTranslation α F) Ψ)
      (translateProfile (normalizingTranslation α F) A) := by
  simpa only [normalizingTranslation_coefficient α hF] using hg.translate (normalizingTranslation α F)

end GiantVortex.CHMO

end
