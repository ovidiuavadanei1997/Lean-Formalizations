module

public import GiantVortex.PositiveRayClassicalDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! One-dimensional regularity for a weak weighted equation on the positive
ray, using the full local Sobolev representative theorem. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

theorem weighted_weak_equation_regularity {f w g : ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hdf : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp (deriv f) 2 (volume.restrict (Icc a b)))
    (hw : ContDiffOn ℝ 1 w (Ioi 0)) (hwnz : ∀ x ∈ Ioi (0 : ℝ), w x ≠ 0)
    (hg : ContinuousOn g (Ioi 0))
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi 0 →
      (∫ x : ℝ, (w x * deriv f x) * deriv ψ x) = -(∫ x : ℝ, g x * ψ x)) :
    ContDiffOn ℝ 2 f (Ioi 0) ∧
      ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y => w y * deriv f y) (g x) x := by
  have hpLp : ∀ a b : ℝ, 0 < a → a ≤ b →
      MemLp (fun x => w x * deriv f x) 2 (volume.restrict (Icc a b)) :=
    fun a b ha hab => continuous_mul_memLp_two_Icc
      (hw.continuousOn.mono fun _ hx => lt_of_lt_of_le ha hx.1) (hdf a b ha hab)
  obtain ⟨C, hAE, _, hpCont, _⟩ := RadialH1Ordinary.local_h1_ac_representative_positive
    hpLp (local_memLp_two_of_continuousOn hg) hweak
  let p : ℝ → ℝ := fun x => C + ∫ t in 1..x, g t
  have hpD : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt p (g x) x :=
    fun _ hx => primitive_hasDerivAt_positive hg C hx
  have hdAE : deriv f =ᵐ[volume.restrict (Ioi 0)] (fun x => p x / w x) := by
    filter_upwards [hAE, ae_restrict_mem measurableSet_Ioi] with x hx hm
    exact (eq_div_iff (hwnz x hm)).mpr ((mul_comm (deriv f x) (w x)).trans hx)
  have hfD : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (p x / w x) x :=
    fun _ hx => hasDerivAt_of_local_ac_of_deriv_ae hf
      (hpCont.div hw.continuousOn hwnz) hdAE hx
  have hpC1 : ContDiffOn ℝ 1 p (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    exact ⟨fun x hx => (hpD x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hg.congr (fun x hx => (hpD x hx).deriv))⟩
  constructor
  · apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    exact ⟨fun x hx => (hfD x hx).differentiableAt.differentiableWithinAt, by simp,
      (hpC1.div hw hwnz).congr (fun x hx => (hfD x hx).deriv)⟩
  · intro x hx
    apply (hpD x hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [(hfD y hy).deriv, mul_div_cancel₀ _ (hwnz y hy)]

end GiantVortex.RadialVariation
end
