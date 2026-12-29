module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

public section
open scoped ContDiff

open Set Function MeasureTheory
open scoped Topology

namespace GiantVortex.RadialH1Ordinary

/-- A smooth function supported in a bounded closed interval, with zero total
integral, has a smooth primitive supported in that same interval. Integrability
is produced from smoothness and bounded support; it is not assumed. -/
theorem compact_primitive_of_integral_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContDiff ℝ ∞ g)
    (hsupport : support g ⊆ Icc a b) (hzero : (∫ x : ℝ, g x) = 0) :
    Integrable g ∧
      ContDiff ℝ ∞ (fun x : ℝ => ∫ t in a..x, g t) ∧
      HasCompactSupport (fun x : ℝ => ∫ t in a..x, g t) ∧
      tsupport (fun x : ℝ => ∫ t in a..x, g t) ⊆ Icc a b ∧
      ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ t in a..y, g t) (g x) x := by
  let P : ℝ → ℝ := fun x => ∫ t in a..x, g t
  have hgcompact : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport
  have hgint : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgcompact
  have hderiv : ∀ x : ℝ, HasDerivAt P (g x) x := by
    intro x
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable a x)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hderiv_eq : deriv P = g := funext fun x => (hderiv x).deriv
  have hPsmooth : ContDiff ℝ ∞ P := by
    apply contDiff_infty_iff_deriv.2
    refine ⟨fun x => (hderiv x).differentiableAt, ?_⟩
    rw [hderiv_eq]
    exact hg
  have hleft : ∀ x : ℝ, x ≤ a → P x = 0 := by
    intro x hx
    calc
      P x = ∫ _ : ℝ in a..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        have ht' : t ∈ Ioo x a := by simpa only [uIoo_of_ge hx] using ht
        by_contra hgt
        exact (not_lt_of_ge (hsupport hgt).1) ht'.2
      _ = 0 := intervalIntegral.integral_zero
  have hright : ∀ x : ℝ, b ≤ x → P x = 0 := by
    intro x hx
    have hax : a ≤ x := hab.trans hx
    have hsx : support g ⊆ Icc a x :=
      fun t ht => ⟨(hsupport ht).1, (hsupport ht).2.trans hx⟩
    calc
      P x = ∫ t in Icc a x, g t := by
        dsimp only [P]
        rw [intervalIntegral.integral_of_le hax, integral_Icc_eq_integral_Ioc]
      _ = ∫ t : ℝ, g t := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        by_contra hgt
        exact ht (hsx hgt)
      _ = 0 := hzero
  have hsP : support P ⊆ Icc a b := by
    intro x hx
    by_contra hxI
    rcases lt_or_ge x a with hxa | hax
    · exact hx (hleft x hxa.le)
    · have hbx : b < x := by
        by_contra hnot
        exact hxI ⟨hax, le_of_not_gt hnot⟩
      exact hx (hright x hbx.le)
  exact ⟨hgint, hPsmooth,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsP,
    closure_minimal hsP isClosed_Icc, hderiv⟩

/-- Produce a smooth test of mass one strictly inside any nonempty bounded
open interval. Its normalization uses Mathlib's actual bump integral theorem. -/
theorem exists_normalized_test_in_interval {a b : ℝ} (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ioo a b ∧ Integrable ρ ∧ (∫ x : ℝ, ρ x) = 1 := by
  let f : ContDiffBump ((a + b) / 2 : ℝ) :=
    { rIn := (b - a) / 8
      rOut := (b - a) / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed,
    ?_, f.integrable_normed, f.integral_normed⟩
  rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro x hx
  change (a + b) / 2 - (b - a) / 4 ≤ x ∧
    x ≤ (a + b) / 2 + (b - a) / 4 at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end GiantVortex.RadialH1Ordinary

end
