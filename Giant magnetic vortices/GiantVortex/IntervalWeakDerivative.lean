module

public import GiantVortex.IntervalAbsolutelyContinuous
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith

/-! # Compact test primitives and one-dimensional weak uniqueness

A smooth function of integral zero supported inside an interval has a smooth,
compactly supported primitive there. Consequently a locally integrable
Banach-valued function with zero weak derivative is constant almost everywhere
on an open interval. An interval-integrable weak derivative therefore gives an
absolutely continuous representative, with derivative almost everywhere.
No boundary trace is imposed; this is the one-dimensional theorem, not yet a
slicing theorem for distributions on higher-dimensional domains.

Adapted from the generic Gallery waves analysis module `WeakDerivativeOneDimensional`.
-/

noncomputable section
@[expose] public section
open MeasureTheory Set Function
open scoped ContDiff
namespace GiantVortex.IntervalCalculus

/-- A zero-integral smooth function supported in an open interval has a compact primitive in its closure. -/
theorem exists_test_primitive_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : support f ⊆ Ioo a b) (hzero : ∫ x, f x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Icc a b ∧
      ∀ x, HasDerivAt ψ (f x) x := by
  have hd (x : ℝ) : HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a x)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hsm : ContDiff ℝ ∞ (fun y => ∫ t in a..y, f t) :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,
      (funext (fun x => (hd x).deriv)).symm ▸ hf⟩
  have hleft (x : ℝ) (hx : x ≤ a) : (∫ t in a..x, f t) = 0 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
    exact neg_eq_zero.mpr (setIntegral_eq_zero_of_forall_eq_zero
      (fun t ht => notMem_support.mp (fun h => not_lt_of_ge ht.2 (hsupp h).1)))
  have hright (x : ℝ) (hx : b ≤ x) : (∫ t in a..x, f t) = 0 :=
    (intervalIntegral.integral_eq_integral_of_support_subset
      (fun t ht => ⟨(hsupp ht).1, (hsupp ht).2.le.trans hx⟩)).trans hzero
  have hs : tsupport (fun y => ∫ t in a..y, f t) ⊆ Icc a b :=
    closure_minimal (fun x hx =>
      ⟨le_of_not_gt (fun h => hx (hleft x h.le)),
        le_of_not_gt (fun h => hx (hright x h.le))⟩) isClosed_Icc
  exact ⟨_, hsm, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs, hs, hd⟩

/-- A compact test function of integral zero has a primitive compactly supported in the same open interval. -/
theorem exists_test_primitive_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ioo a b) (hzero : ∫ x, f x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      ∀ x, HasDerivAt ψ (f x) x := by
  by_cases he : (tsupport f).Nonempty
  · obtain ⟨m, hm⟩ := hc.exists_isLeast he
    obtain ⟨M, hM⟩ := hc.exists_isGreatest he
    obtain ⟨a', haa', ha'm⟩ := exists_between (hsupp hm.1).1
    obtain ⟨b', hMb', hb'b⟩ := exists_between (hsupp hM.1).2
    obtain ⟨ψ, hψ, hcψ, hsψ, hdψ⟩ := exists_test_primitive_of_integral_eq_zero hf
      (fun x hx => ⟨ha'm.trans_le (hm.2 (subset_tsupport f hx)),
        (hM.2 (subset_tsupport f hx)).trans_lt hMb'⟩) hzero
    exact ⟨ψ, hψ, hcψ, fun x hx =>
      ⟨haa'.trans_le (hsψ hx).1, (hsψ hx).2.trans_lt hb'b⟩, hdψ⟩
  · have hf0 : f = 0 := tsupport_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp he)
    exact ⟨(fun _ : ℝ => 0), contDiff_const, (by simp [HasCompactSupport]),
      by simp, fun x => by simpa only [hf0, Pi.zero_apply] using hasDerivAt_const x (0 : ℝ)⟩

/-- Every nonempty open interval contains a smooth compactly supported test function of integral one. -/
theorem exists_normalized_testFunction_Ioo {a b : ℝ} (hab : a < b) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioo a b ∧ (∫ x, η x) = 1 := by
  let η : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  refine ⟨η.normed volume, η.contDiff_normed, η.hasCompactSupport_normed, ?_, η.integral_normed⟩
  rw [η.tsupport_normed_eq]
  intro x hx
  have hx' : -(b - a) / 4 ≤ x - (a + b) / 2 ∧ x - (a + b) / 2 ≤ (b - a) / 4 := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, abs_le, neg_div, η] using hx
  exact ⟨by linarith only [hx'.1, hab], by linarith only [hx'.2, hab]⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A continuous compact test function can be paired with a locally integrable function on its domain. -/
theorem integrable_test_smul_of_locallyIntegrableOn {f : ℝ → F} {U : Set ℝ}
    (hf : LocallyIntegrableOn f U) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ U) :
    Integrable (fun x => φ x • f x) := by
  have hfi : Integrable ((tsupport φ).indicator f) :=
    (integrable_indicator_iff hcφ.measurableSet).mpr
      (hf.integrableOn_compact_subset hsφ hcφ)
  refine (hfi.smul_of_top_right (hφ.memLp_top_of_hasCompactSupport hcφ volume)).congr
    (Filter.Eventually.of_forall (fun x => ?_))
  change φ x • (tsupport φ).indicator f x = φ x • f x
  by_cases hx : x ∈ tsupport φ
  · simp only [indicator_of_mem hx]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- Zero weak derivative on an open interval implies constancy almost everywhere, for Banach targets. -/
theorem ae_eq_const_of_integral_deriv_test_smul_eq_zero {f : ℝ → F} {a b : ℝ}
    (hab : a < b) (hf : LocallyIntegrableOn f (Ioo a b))
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      (∫ x, deriv ψ x • f x) = 0) :
    ∃ c : F, ∀ᵐ x, x ∈ Ioo a b → f x = c := by
  obtain ⟨η, hη, hcη, hsη, hiη⟩ := exists_normalized_testFunction_Ioo hab
  let c : F := ∫ x, η x • f x
  refine ⟨c, ?_⟩
  suffices h : ∀ᵐ x, x ∈ Ioo a b → f x - c = 0 by simpa only [sub_eq_zero] using h
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.sub (continuous_const.locallyIntegrable.locallyIntegrableOn _)) (fun φ hφ hcφ hsφ => ?_)
  have hiφ : Integrable (fun x => φ x • f x) :=
    integrable_test_smul_of_locallyIntegrableOn hf hφ.continuous hcφ hsφ
  have hiηf : Integrable (fun x => η x • f x) :=
    integrable_test_smul_of_locallyIntegrableOn hf hη.continuous hcη hsη
  let χ : ℝ → ℝ := fun x => φ x - (∫ t, φ t) * η x
  have hχ : ContDiff ℝ ∞ χ := hφ.sub (contDiff_const.mul hη)
  have hcχ : HasCompactSupport χ :=
    hcφ.comp₂_left (m := fun s t : ℝ => s - (∫ t, φ t) * t) hcη (show (0 : ℝ) - (∫ t, φ t) * 0 = 0 by simp)
  have hsχ : tsupport χ ⊆ Ioo a b :=
    (tsupport_binop_subset (fun s t : ℝ => s - (∫ t, φ t) * t) (by simp) φ η).trans
      (union_subset hsφ hsη)
  have hiχ : (∫ x, χ x) = 0 := by
    simp only [χ, integral_sub (hφ.continuous.integrable_of_hasCompactSupport hcφ)
      ((hη.continuous.integrable_of_hasCompactSupport hcη).const_mul _),
      integral_const_mul, hiη, mul_one, sub_self]
  obtain ⟨ψ, hψ, hcψ, hsψ, hdψ⟩ := exists_test_primitive_Ioo hχ hcχ hsχ hiχ
  have hz : (∫ x, χ x • f x) = 0 := by
    simpa only [(funext (fun x => (hdψ x).deriv))] using hweak ψ hψ hcψ hsψ
  simp only [χ, sub_smul, mul_smul] at hz
  rw [integral_sub hiφ (show Integrable (fun x => (∫ t, φ t) • (η x • f x)) from hiηf.smul _),
    integral_smul] at hz
  simpa only [smul_sub, integral_sub hiφ
    ((hφ.continuous.integrable_of_hasCompactSupport hcφ).smul_const c),
    integral_smul_const, c] using hz

/-- An absolutely continuous function satisfies the weak derivative test identity on an interval. -/
theorem integral_test_smul_eq_neg_of_absolutelyContinuous {f g : ℝ → F} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt f (g x) x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsφ : tsupport φ ⊆ Ioo a b) :
    (∫ x, φ x • g x) = -(∫ x, deriv φ x • f x) := by
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hJ₁ : IntervalIntegrable (fun x => deriv φ x • f x) volume a b :=
    ((hφ.continuous_deriv (by simp)).continuousOn.smul hf.continuousOn).intervalIntegrable
  have hJ₂ : IntervalIntegrable (fun x => φ x • g x) volume a b :=
    hg.continuousOn_smul hφ.continuous.continuousOn
  have hprod : AbsolutelyContinuousOnInterval (fun x => φ x • f x) a b := hφac.fun_smul hf
  have hD : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (fun x => φ x • f x)
      (deriv φ x • f x + φ x • g x) x := by
    filter_upwards [hd] with x hdx hx
    simpa only [add_comm] using (hφ.differentiable (by simp) x).hasDerivAt.fun_smul (hdx hx)
  have hFTC := integral_eq_sub_of_absolutelyContinuous_ae_hasDerivAt hprod (hJ₁.add hJ₂) hD
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hsφ h).1)
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hsφ h).2)
  have hs₁ : support (fun x => deriv φ x • f x) ⊆ Ioc a b :=
    (support_smul_subset_left _ _).trans
      (support_deriv_subset.trans (hsφ.trans Ioo_subset_Ioc_self))
  have hs₂ : support (fun x => φ x • g x) ⊆ Ioc a b :=
    (support_smul_subset_left _ _).trans ((subset_tsupport φ).trans (hsφ.trans Ioo_subset_Ioc_self))
  have hz : (∫ x, deriv φ x • f x) + (∫ x, φ x • g x) = 0 := by
    simpa only [Pi.add_apply, intervalIntegral.integral_add hJ₁ hJ₂,
      intervalIntegral.integral_eq_integral_of_support_subset hs₁,
      intervalIntegral.integral_eq_integral_of_support_subset hs₂, ha, hb, zero_smul, sub_zero]
      using hFTC
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hz)

/-- An integrable weak derivative gives an absolutely continuous representative on an interval.
The original function is identified only almost everywhere in the open interval. -/
theorem exists_absolutelyContinuous_of_weak_derivative {f g : ℝ → F} {a b : ℝ}
    (hab : a < b) (hf : LocallyIntegrableOn f (Ioo a b))
    (hg : IntervalIntegrable g volume a b)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ x, φ x • g x) = -(∫ x, deriv φ x • f x)) :
    ∃ u : ℝ → F, AbsolutelyContinuousOnInterval u a b ∧
      (∀ᵐ x, x ∈ Ioo a b → f x = u x) ∧
      ∀ᵐ x, x ∈ uIcc a b → HasDerivAt u (g x) x := by
  let G : ℝ → F := fun x => ∫ t in a..x, g t
  have hG : AbsolutelyContinuousOnInterval G a b :=
    absolutelyContinuousOnInterval_integral hg left_mem_uIcc
  have hDG : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt G (g x) x :=
    hg.ae_hasDerivAt_integral.mono (fun x hx hmem => hx hmem a left_mem_uIcc)
  have hGloc : LocallyIntegrableOn G (Ioo a b) :=
    ((hG.continuousOn.integrableOn_compact isCompact_uIcc).mono_set
      (Ioo_subset_Icc_self.trans Icc_subset_uIcc)).locallyIntegrableOn
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ x, deriv φ x • (f x - G x)) = 0 := by
    intro φ hφ hcφ hsφ
    have hi₁ := integrable_test_smul_of_locallyIntegrableOn hf
      (hφ.continuous_deriv (by simp)) hcφ.deriv (tsupport_deriv_subset.trans hsφ)
    have hi₂ := integrable_test_smul_of_locallyIntegrableOn hGloc
      (hφ.continuous_deriv (by simp)) hcφ.deriv (tsupport_deriv_subset.trans hsφ)
    have he : (∫ x, deriv φ x • f x) = (∫ x, deriv φ x • G x) :=
      neg_inj.mp ((hweak φ hφ hcφ hsφ).symm.trans
        (integral_test_smul_eq_neg_of_absolutelyContinuous hG hg hDG hφ hsφ))
    simp only [smul_sub, integral_sub hi₁ hi₂, he, sub_self]
  obtain ⟨C, hC⟩ := ae_eq_const_of_integral_deriv_test_smul_eq_zero hab (hf.sub hGloc) hzero
  refine ⟨fun x => C + G x, contDiffOn_const.absolutelyContinuousOnInterval.fun_add hG, ?_, ?_⟩
  · exact hC.mono (fun x hx hmem =>
      sub_eq_iff_eq_add.mp (by simpa only [Pi.sub_apply] using hx hmem))
  · exact hDG.mono (fun x hx hmem => (hx hmem).const_add C)

end GiantVortex.IntervalCalculus
end
