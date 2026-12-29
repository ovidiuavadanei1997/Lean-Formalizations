module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Generic unit-secant derivative decay. No source profile, convexity,
coefficient estimate, or derivative-limit premise is supplied. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.Calculus

/-- A global classical real function with a finite limit and vanishing
second derivative has vanishing first derivative at positive infinity. -/
theorem tendsto_deriv_zero_of_tendsto_of_second_deriv_zero
    (f : ℝ → ℝ) (L : ℝ) (hf : ContDiff ℝ 2 f)
    (hlimit : Tendsto f atTop (𝓝 L))
    (hsecond : Tendsto (deriv (deriv f)) atTop (𝓝 0)) :
    Tendsto (deriv f) atTop (𝓝 0) := by
  have hplus : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hsecant : Tendsto (fun x : ℝ => f (x + 1) - f x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (hlimit.comp hplus).sub hlimit
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hsecond) (ε / 2) hhalf)
  filter_upwards [(Metric.tendsto_nhds.mp hsecant) (ε / 2) hhalf,
    eventually_ge_atTop A] with x hxsec hxA
  have hinterval : x < x + 1 := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hinterval
    hf.continuous.continuousOn (hf.differentiable (by norm_num)).differentiableOn
  have hden : x + 1 - x = 1 := by ring
  rw [hden, div_one] at hslope
  have hnear : dist (deriv f c) 0 < ε / 2 := by
    simpa only [hslope] using hxsec
  have hbound : ∀ z ∈ Icc x (x + 1), ‖deriv (deriv f) z‖ ≤ ε / 2 := by
    intro z hz
    simpa only [dist_zero_right] using (hA z (hxA.trans hz.1)).le
  have hdiff := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hf.differentiable_deriv_two z) hbound
    (show x ∈ Icc x (x + 1) from ⟨le_rfl, hinterval.le⟩)
    (show c ∈ Icc x (x + 1) from ⟨hc.1.le, hc.2.le⟩)
  have hwidth : ‖c - x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
    linarith only [hc.2]
  have hclose : ‖deriv f c - deriv f x‖ ≤ ε / 2 :=
    hdiff.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hwidth hhalf.le)
  have hdist : dist (deriv f x) (deriv f c) ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact hclose
  have htriangle : dist (deriv f x) 0 ≤
      dist (deriv f x) (deriv f c) + dist (deriv f c) 0 :=
    dist_triangle _ _ _
  linarith only [htriangle, hdist, hnear]

end GiantVortex.Calculus

end
