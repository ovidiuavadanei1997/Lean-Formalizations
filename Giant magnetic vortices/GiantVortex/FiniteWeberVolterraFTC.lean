module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Closed-interval primitive calculus for the two finite Volterra operators. -/

public section

open Set MeasureTheory

namespace GiantVortex.FiniteWeberVolterra

theorem primitive_hasDerivWithinAt_right {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y => ∫ t in a..y, f t) (f x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)

theorem primitive_hasDerivWithinAt_left {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y => ∫ t in y..b, f t) (-f x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_left
    ((hf.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)

theorem contDiffOn_one_of_hasDerivWithinAt {a b : ℝ} (hab : a < b)
    {f df : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (df x) (Icc a b) x)
    (hdf : ContinuousOn df (Icc a b)) : ContDiffOn ℝ 1 f (Icc a b) := by
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun x hx => (hd x hx).differentiableWithinAt,
      hdf.congr (fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc hab x hx))⟩

theorem primitive_continuousOn_right {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun y => ∫ t in a..y, f t) (Icc a b) := by
  exact fun x hx => (primitive_hasDerivWithinAt_right hf hx).continuousWithinAt

theorem primitive_continuousOn_left {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun y => ∫ t in y..b, f t) (Icc a b) := by
  exact fun x hx => (primitive_hasDerivWithinAt_left hf hx).continuousWithinAt

end GiantVortex.FiniteWeberVolterra

end
