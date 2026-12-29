module

public import GiantVortex.RadialMaximumPrinciple
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! Scalar maximum principles with a general first-order drift. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem scalar_drift_maximum_principle {f p V : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hV : ∀ x ∈ Ioo a b, 0 < V x)
    (hOp : ∀ x ∈ Ioo a b,
      0 ≤ deriv (deriv f) x + p x * deriv f x - V x * f x) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  intro y hy
  by_contra h
  have hfy : 0 < f y := lt_of_not_ge h
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ hc
  have hfx : 0 < f x := hfy.trans_le (hmax hy)
  have hax : a < x := lt_of_le_of_ne hx.1 (fun he => by subst x; exact (not_lt_of_ge ha) hfx)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun he => by subst x; exact (not_lt_of_ge hb) hfx)
  have hm := hmax.isLocalMax (Icc_mem_nhds hax hxb)
  have hdd := RadialOrigin.second_deriv_nonpos_of_localMax hm
    (hc.continuousAt (Icc_mem_nhds hax hxb))
  have hp := mul_pos (hV x ⟨hax, hxb⟩) hfx
  have hop := hOp x ⟨hax, hxb⟩
  rw [hm.deriv_eq_zero, mul_zero, add_zero] at hop
  linarith only [hdd, hp, hop]

theorem scalar_drift_maximum_principle_atTop {f p V : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Ici a)) (ha : f a ≤ 0)
    (hlim : Tendsto f atTop (𝓝 0))
    (hV : ∀ x ∈ Ioi a, 0 < V x)
    (hOp : ∀ x ∈ Ioi a,
      0 ≤ deriv (deriv f) x + p x * deriv f x - V x * f x) :
    ∀ x ∈ Ici a, f x ≤ 0 := by
  intro x hx
  by_contra h
  have hfx : 0 < f x := lt_of_not_ge h
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop x).and
    (hlim.eventually_lt_const (half_pos hfx))).exists
  have hbound := scalar_drift_maximum_principle
    (f := fun t => f t - f x / 2) (p := p) (V := V) (a := a) (b := T)
    ((hc.mono (fun _ ht => ht.1)).sub continuousOn_const)
    (by linarith only [ha, hfx]) (by linarith only [hsmall])
    (fun t ht => hV t ht.1) (fun t ht => ?_)
  · have hh := hbound x ⟨hx, hT⟩
    linarith only [hh, hfx]
  · simp only [deriv_sub_const_fun]
    have hh := hOp t ht.1
    have hp := mul_pos (hV t ht.1) (half_pos hfx)
    linarith only [hh, hp]

end GiantVortex
end
