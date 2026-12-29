module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A generic fixed-unit-interval mean value argument for limiting slopes. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Calculus

/-- If a differentiable real function and its derivative both have finite
limits at positive infinity, the derivative limit is zero. -/
theorem deriv_limit_eq_zero_of_tendsto
    (f : ℝ → ℝ) (ell d : ℝ) (hf : Differentiable ℝ f)
    (hlimit : Tendsto f atTop (𝓝 ell))
    (hderiv : Tendsto (deriv f) atTop (𝓝 d)) : d = 0 := by
  have hex : ∀ x : ℝ, ∃ c ∈ Ioo x (x + 1), deriv f c = f (x + 1) - f x := by
    intro x
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope f (by linarith : x < x + 1) hf.continuous.continuousOn hf.differentiableOn
    exact ⟨c, hc, by simpa only [add_sub_cancel_left, div_one] using heq⟩
  choose c hc heq using hex
  have hcTop : Tendsto c atTop atTop := tendsto_atTop_mono (fun x => (hc x).1.le) tendsto_id
  have hplus : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hsecant : Tendsto (fun x => f (x + 1) - f x) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, sub_self] using (hlimit.comp hplus).sub hlimit
  have hzero : Tendsto (fun x => deriv f (c x)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [heq] using hsecant
  exact tendsto_nhds_unique (hderiv.comp hcTop) hzero

end GiantVortex.Calculus
end
