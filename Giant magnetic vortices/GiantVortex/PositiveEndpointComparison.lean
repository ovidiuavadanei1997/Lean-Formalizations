module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.LeftRightNhds

/-! Derivative comparison with a one-sided endpoint limit. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem le_limit_of_deriv_nonpos {f d : ℝ → ℝ} {ρ c : ℝ}
    (hd : ∀ x ∈ Ioc 0 ρ, HasDerivAt f (d x) x)
    (hdnonpos : ∀ x ∈ Ioc 0 ρ, d x ≤ 0)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 c)) : ∀ x ∈ Ioc 0 ρ, f x ≤ c := by
  have hanti : AntitoneOn f (Ioc 0 ρ) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 ρ)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hdnonpos x (interior_subset hx))
  intro x hx
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
  exact hanti ⟨hy.1, hy.2.le.trans hx.2⟩ hx hy.2.le

theorem limit_le_of_deriv_nonneg {f d : ℝ → ℝ} {ρ c : ℝ}
    (hd : ∀ x ∈ Ioc 0 ρ, HasDerivAt f (d x) x)
    (hdnonneg : ∀ x ∈ Ioc 0 ρ, 0 ≤ d x)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 c)) : ∀ x ∈ Ioc 0 ρ, c ≤ f x := by
  have hmono : MonotoneOn f (Ioc 0 ρ) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 ρ)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hdnonneg x (interior_subset hx))
  intro x hx
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
  exact hmono ⟨hy.1, hy.2.le.trans hx.2⟩ hx hy.2.le

end GiantVortex.RadialOrigin
end
