module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import GiantVortex.PositiveRayContinuousLp

/-! Compactly supported interval tests for a weak limit on the positive ray. -/

public section
open MeasureTheory Set Filter Topology
namespace GiantVortex.RadialDirect

private theorem integral_indicator_Icc_mul {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (k u : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), (Icc A B).indicator k r * u r) = ∫ r in A..B, k r * u r := by
  have hs : Icc A B ⊆ Ioi (0 : ℝ) := fun _ hx => hA.trans_le hx.1
  simp_rw [← Set.indicator_mul_left]
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hs,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hAB]

private theorem tendsto_integral_mul_of_le {u : ℕ → ℝ → ℝ} {v k : ℝ → ℝ}
    (hw : ∀ h : ℝ → ℝ, MemLp h 2 (volume.restrict (Ioi 0)) →
      Tendsto (fun i => ∫ r in Ioi (0 : ℝ), h r * u i r) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), h r * v r)))
    (hk : ContinuousOn k (Ioi 0)) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Tendsto (fun i => ∫ r in A..B, k r * u i r) atTop (𝓝 (∫ r in A..B, k r * v r)) := by
  have hs : Icc A B ⊆ Ioi (0 : ℝ) := fun _ hx => hA.trans_le hx.1
  have htest : MemLp ((Icc A B).indicator k) 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hs]
    exact RadialVariation.memLp_of_continuousOn_Icc 2 (hk.mono hs)
  simpa only [integral_indicator_Icc_mul hA hAB] using hw _ htest

/-- A continuous multiplier can be tested on any oriented interval inside the ray,
including one traversed towards the origin. -/
theorem tendsto_intervalIntegral_mul_of_weak {u : ℕ → ℝ → ℝ} {v k : ℝ → ℝ}
    (hw : ∀ h : ℝ → ℝ, MemLp h 2 (volume.restrict (Ioi 0)) →
      Tendsto (fun i => ∫ r in Ioi (0 : ℝ), h r * u i r) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), h r * v r)))
    (hk : ContinuousOn k (Ioi 0)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun i => ∫ r in A..B, k r * u i r) atTop (𝓝 (∫ r in A..B, k r * v r)) := by
  rcases le_total A B with h | h
  · exact tendsto_integral_mul_of_le hw hk hA h
  · simpa only [intervalIntegral.integral_symm B A] using
      (tendsto_integral_mul_of_le hw hk hB h).neg

end GiantVortex.RadialDirect
end
