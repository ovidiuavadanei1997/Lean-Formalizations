module

public import GiantVortex.RadialMaximumPrinciple
import Mathlib.Tactic.Linarith

/-! A finite-interval maximum principle for the Langer equation. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem nonpos_of_positive_curvature {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hcurve : ∀ x ∈ Ioo a b, 0 < f x → 0 < deriv (deriv f) x) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  intro y hy
  by_contra h
  have hfy : 0 < f y := lt_of_not_ge h
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ hc
  have hfx : 0 < f x := hfy.trans_le (hmax hy)
  have hax : a < x := lt_of_le_of_ne hx.1 (fun he => by subst x; exact (not_lt_of_ge ha) hfx)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun he => by subst x; exact (not_lt_of_ge hb) hfx)
  have hm := hmax.isLocalMax (Icc_mem_nhds hax hxb)
  exact (hcurve x ⟨hax, hxb⟩ hfx).not_ge
    (RadialOrigin.second_deriv_nonpos_of_localMax hm (hc.continuousAt (Icc_mem_nhds hax hxb)))

end GiantVortex.RadialCore
end
