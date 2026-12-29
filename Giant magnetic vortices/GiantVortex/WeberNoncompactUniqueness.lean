module

public import GiantVortex.WeberDecayingTailClassification
import Mathlib.Tactic.Ring

/-! Raw uniqueness for the forced Weber boundary problem, without weighted or derivative decay assumptions. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ScalarHalfLine

theorem weber_forced_unique {β K : ℝ} (hβ : 0 < β) {d dp F u up v vp : ℝ → ℝ}
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x ∧
      HasDerivWithinAt dp ((β * x ^ 2 - β) * d x) (Ici K) x)
    (hpos : ∀ x ∈ Ici K, 0 < d x) (hdlim : Tendsto d atTop (𝓝 0))
    (hu : ∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x ∧
      HasDerivWithinAt up ((β * x ^ 2 - β) * u x + F x) (Ici K) x)
    (hv : ∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x ∧
      HasDerivWithinAt vp ((β * x ^ 2 - β) * v x + F x) (Ici K) x)
    (hK : u K = v K) (hulim : Tendsto u atTop (𝓝 0)) (hvlim : Tendsto v atTop (𝓝 0)) :
    ∀ x ∈ Ici K, u x = v x ∧ up x = vp x := by
  have hj : ∀ x ∈ Ici K,
      HasDerivWithinAt (fun t => u t - v t) (up x - vp x) (Ici K) x ∧
      HasDerivWithinAt (fun t => up t - vp t) ((β * x ^ 2 - β) * (u x - v x)) (Ici K) x :=
    fun x hx => ⟨((hu x hx).1.sub (hv x hx).1),
      ((hu x hx).2.sub (hv x hx).2).congr_deriv (by ring)⟩
  obtain ⟨a, ha⟩ := weber_decaying_tail_proportional hβ d dp (fun t => u t - v t)
    (fun t => up t - vp t) (fun x hx => (hd x hx).1.continuousWithinAt)
    (fun x hx => (hd x hx).2.continuousWithinAt) (fun x hx => (hj x hx).1.continuousWithinAt)
    (fun x hx => (hj x hx).2.continuousWithinAt)
    (fun x hx => ⟨(hd x hx.le).1.hasDerivAt (Ici_mem_nhds hx),
      (hd x hx.le).2.hasDerivAt (Ici_mem_nhds hx)⟩)
    (fun x hx => ⟨(hj x hx.le).1.hasDerivAt (Ici_mem_nhds hx),
      (hj x hx.le).2.hasDerivAt (Ici_mem_nhds hx)⟩) hpos hdlim
    (by simpa only [sub_self] using hulim.sub hvlim)
  have ha0 : a = 0 := (mul_eq_zero.mp
    ((ha K le_rfl).1.symm.trans (sub_eq_zero.mpr hK))).resolve_right (hpos K le_rfl).ne'
  simpa only [ha0, zero_mul, sub_eq_zero] using ha

end GiantVortex.ScalarHalfLine
end
