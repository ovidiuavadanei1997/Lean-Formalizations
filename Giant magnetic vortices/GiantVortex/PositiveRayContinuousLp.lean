module

public import GiantVortex.LocalH1Representative
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Local integrability and weak-test conversions on the positive ray. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace GiantVortex.RadialVariation

theorem memLp_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ} (p : ℝ≥0∞)
    (hf : ContinuousOn f (Icc a b)) : MemLp f p (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

theorem continuous_mul_memLp_two_Icc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    MemLp (fun x => f x * g x) 2 (volume.restrict (Icc a b)) :=
  (memLp_of_continuousOn_Icc ∞ hf).fun_mul hg

theorem local_memLp_two_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ∀ a b : ℝ, 0 < a → a ≤ b → MemLp f 2 (volume.restrict (Icc a b)) :=
  fun _ _ ha _ => memLp_of_continuousOn_Icc 2 (hf.mono fun _ hx => lt_of_lt_of_le ha hx.1)

theorem weak_identity_of_test_sum_zero {p g ψ : ℝ → ℝ}
    (hp : LocallyIntegrableOn p (Ioi 0)) (hg : LocallyIntegrableOn g (Ioi 0))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi 0)
    (hz : (∫ x in Ioi (0 : ℝ), p x * deriv ψ x + g x * ψ x) = 0) :
    (∫ x : ℝ, p x * deriv ψ x) = -(∫ x : ℝ, g x * ψ x) := by
  have hdψ : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hsdψ : tsupport (deriv ψ) ⊆ Ioi (0 : ℝ) := tsupport_deriv_subset.trans hs
  have hIp : Integrable (fun x : ℝ => p x * deriv ψ x) := by
    simpa only [mul_comm] using
      RadialH1Ordinary.integrable_mul_of_positive_test hp hdψ hc.deriv hsdψ
  have hIg : Integrable (fun x : ℝ => g x * ψ x) := by
    simpa only [mul_comm] using
      RadialH1Ordinary.integrable_mul_of_positive_test hg hψ hc hs
  have he : (∫ x in Ioi (0 : ℝ), p x * deriv ψ x + g x * ψ x) =
      ∫ x : ℝ, p x * deriv ψ x + g x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      have h1 : deriv ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsdψ h))
      simp only [h0, h1, mul_zero, add_zero]
  rw [he, integral_add hIp hIg] at hz
  exact eq_neg_of_add_eq_zero_left hz

end GiantVortex.RadialVariation
end
