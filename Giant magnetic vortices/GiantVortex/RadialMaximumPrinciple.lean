module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Scalar maximum principles used to realize the regular-singular barrier. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hp : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm, hmin] with y hy hy'
    exact le_antisymm hy hy'
  have hz : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  exact hp.ne' hz

theorem radial_maximum_principle {f P : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hP : ∀ x ∈ Ioo a b, 0 < P x)
    (hOp : ∀ x ∈ Ioo a b,
      0 ≤ x ^ 2 * deriv (deriv f) x + x * deriv f x - P x * f x) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  intro y hy
  by_contra h
  have hfy : 0 < f y := lt_of_not_ge h
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ hc
  have hfx : 0 < f x := hfy.trans_le (hmax hy)
  have hax : a < x := lt_of_le_of_ne hx.1 (fun he => by subst x; exact (not_lt_of_ge ha) hfx)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun he => by subst x; exact (not_lt_of_ge hb) hfx)
  have hm := hmax.isLocalMax (Icc_mem_nhds hax hxb)
  have hdd := second_deriv_nonpos_of_localMax hm (hc.continuousAt (Icc_mem_nhds hax hxb))
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hdd
  have hp := mul_pos (hP x ⟨hax, hxb⟩) hfx
  have hop := hOp x ⟨hax, hxb⟩
  rw [hm.deriv_eq_zero, mul_zero, add_zero] at hop
  linarith only [hn, hp, hop]

end GiantVortex.RadialOrigin
end
