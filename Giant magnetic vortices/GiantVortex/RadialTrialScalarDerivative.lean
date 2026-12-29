module

public import GiantVortex.RadialTrialRegularity

/-! One fixed derivative bound for the manuscript's translated scalar cutoff. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialTrial

theorem scalar_deriv (R x : ℝ) :
    deriv (scalar R) x = deriv Real.smoothTransition (x - R) := by
  have hd : HasDerivAt (scalar R) (deriv Real.smoothTransition (x - R)) x := by
    change HasDerivAt (fun r => Real.smoothTransition (r - R))
      (deriv Real.smoothTransition (x - R)) x
    simpa only [Function.comp_def, mul_one] using
      (Real.smoothTransition.contDiff.differentiable (n := 1) (by norm_num)
      (x - R)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const R)
  exact hd.deriv

theorem scalar_deriv_zero_left {R x : ℝ} (hx : x < R) : deriv (scalar R) x = 0 := by
  have heq : scalar R =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact scalar_eq_zero hy.le
  simpa only [deriv_const] using heq.deriv_eq

theorem scalar_deriv_zero_right {R x : ℝ} (hx : R + 1 < x) : deriv (scalar R) x = 0 := by
  have heq : scalar R =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact scalar_eq_one hy.le
  simpa only [deriv_const] using heq.deriv_eq

theorem exists_scalar_deriv_bound : ∃ D > 0, ∀ R x : ℝ, |deriv (scalar R) x| ≤ D := by
  have hc : ContinuousOn (deriv (scalar 0)) (Icc (0 : ℝ) 1) :=
    ((scalar_contDiff 0).continuous_deriv (by simp)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro R x
  by_cases hleft : x < R
  · rw [scalar_deriv_zero_left hleft, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  by_cases hright : R + 1 < x
  · rw [scalar_deriv_zero_right hright, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  have hm : x - R ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (le_of_not_gt hleft), by linarith⟩
  have h := (hC (x - R) hm).trans (le_max_left C 1)
  simpa only [Real.norm_eq_abs, scalar_deriv, sub_zero] using h

end GiantVortex.RadialTrial
end
