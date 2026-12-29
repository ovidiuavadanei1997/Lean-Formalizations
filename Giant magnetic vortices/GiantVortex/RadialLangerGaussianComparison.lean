module

public import GiantVortex.SchrodingerMaximumPrinciple
public import GiantVortex.RadialLinearBarrier
public import GiantVortex.ShiftedGaussianCalculus
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Gaussian comparison at a singular left endpoint, using a one-sided trace. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem gaussian_comparison_at_zero {f : ℝ → ℝ} {B κ R b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hB : 0 < B) (hκ : 0 < κ)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hfb : f b ≤ B * Real.exp (-κ * (R - b) ^ 2))
    (hcurve : ∀ x ∈ Ioc 0 b,
      4 * κ ^ 2 * (R - x) ^ 2 * f x ≤ deriv (deriv f) x) :
    ∀ x ∈ Ioc 0 b, f x ≤ B * Real.exp (-κ * (R - x) ^ 2) := by
  let g : ℝ → ℝ := fun r => B * Real.exp (-κ * (R - r) ^ 2)
  have hg : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have hgp : ∀ r, 0 < g r := fun r => mul_pos hB (Real.exp_pos _)
  have hlim : Tendsto (fun r => f r - g r) (𝓝[>] 0) (𝓝 (-g 0)) := by
    simpa only [zero_sub] using h0.sub (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨δ, hδ, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (Iio_mem_nhds (neg_neg_of_pos (hgp 0))))
  intro x hx
  let a := min (x / 2) δ
  have ha : 0 < a := lt_min (half_pos hx.1) hδ
  have hax : a < x := (min_le_left _ _).trans_lt (half_lt_self hx.1)
  have hfa : f a - g a ≤ 0 := (hnear ⟨ha, min_le_right _ _⟩).le
  have hc : ContinuousOn (fun r => f r - g r) (Icc a b) :=
    (hf.continuousOn.mono (fun r hr => ha.trans_le hr.1)).sub hg.continuous.continuousOn
  have hposcurve : ∀ y ∈ Ioo a b, 0 < f y - g y →
      0 < deriv (deriv (fun r => f r - g r)) y := by
    intro y hy hpos
    have hy0 : 0 < y := ha.trans hy.1
    rw [RadialOrigin.second_deriv_sub_on_positive hf
      (fun r _ => (hg.differentiable (by norm_num)) r) hy0
      (hg.differentiable_deriv_two y)]
    change 0 < deriv (deriv f) y - deriv (deriv (fun r => B * Real.exp (-κ * (R - r) ^ 2))) y
    rw [shifted_gaussian_second_deriv]
    have hterm : 0 ≤ 4 * κ ^ 2 * (R - y) ^ 2 * (f y - g y) := by positivity
    have hstrict : 0 < 2 * κ * g y := mul_pos (mul_pos (by norm_num) hκ) (hgp y)
    change 0 < deriv (deriv f) y - (4 * κ ^ 2 * (R - y) ^ 2 - 2 * κ) * g y
    nlinarith only [hcurve y ⟨hy0, hy.2.le⟩, hterm, hstrict]
  exact sub_nonpos.mp (nonpos_of_positive_curvature hc hfa
    (sub_nonpos.mpr hfb) hposcurve x ⟨hax.le, hx.2⟩)

end GiantVortex.RadialCore
end
