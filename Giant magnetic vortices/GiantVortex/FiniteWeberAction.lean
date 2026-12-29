module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The finite action and its genuine closed-interval derivatives. -/

public section
open Set MeasureTheory
namespace GiantVortex.FiniteWeber

@[expose] noncomputable def action (p : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ s in a..x, p s

theorem hasDerivWithinAt_action {a b x : ℝ} (p : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (action p a) (p x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hp.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hp.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hp x hx)

theorem derivWithin_action {a b x : ℝ} (p : ℝ → ℝ) (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hx : x ∈ Icc a b) :
    derivWithin (action p a) (Icc a b) x = p x := by
  exact (hasDerivWithinAt_action p hp hx).derivWithin (uniqueDiffOn_Icc hab x hx)

theorem contDiffOn_action {a b : ℝ} (p : ℝ → ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) :
    ContDiffOn ℝ 2 (action p a) (Icc a b) := by
  apply (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Icc hab)).2
  exact ⟨fun x hx => (hasDerivWithinAt_action p hp.continuousOn hx).differentiableWithinAt,
    by simp, hp.congr (fun x hx => derivWithin_action p hab hp.continuousOn hx)⟩

theorem monotoneOn_action {a b : ℝ} (p : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 ≤ p x) :
    MonotoneOn (action p a) (Icc a b) := by
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hasDerivWithinAt_action p hp hx).continuousWithinAt)
    (fun x hx => (hasDerivWithinAt_action p hp (interior_subset hx)).mono interior_subset)
    (fun x hx => hp0 x (interior_subset hx))

end GiantVortex.FiniteWeber
end
