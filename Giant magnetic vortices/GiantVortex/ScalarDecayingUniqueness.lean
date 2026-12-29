module

public import GiantVortex.ScalarDriftMaximumPrinciple
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Unrestricted uniqueness of the decaying Dirichlet solution for a positive
scalar potential. No sign or derivative limit is imposed on the competitor. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem scalar_decaying_zero {f fp V : ℝ → ℝ} {K : ℝ}
    (hc : ContinuousOn f (Ici K)) (hK : f K = 0)
    (hlim : Tendsto f atTop (𝓝 0))
    (hV : ∀ x ∈ Ioi K, 0 < V x)
    (hf : ∀ x ∈ Ioi K, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Ioi K, HasDerivAt fp (V x * f x) x) :
    ∀ x ∈ Ici K, f x = 0 := by
  have hdd : ∀ x ∈ Ioi K, deriv (deriv f) x = V x * f x := by
    intro x hx
    have heq : deriv f =ᶠ[𝓝 x] fp := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hf t ht).deriv
    exact ((hfp x hx).congr_of_eventuallyEq heq).deriv
  have hle := scalar_drift_maximum_principle_atTop (p := fun _ => 0) hc
    hK.le hlim hV (fun x hx => by rw [hdd x hx]; simp)
  have hneg : Tendsto (fun x => -f x) atTop (𝓝 0) := by simpa only [neg_zero] using hlim.neg
  have hge := scalar_drift_maximum_principle_atTop (f := fun x => -f x) (p := fun _ => 0)
    hc.neg (by rw [hK, neg_zero]) hneg hV (fun x hx => ?_)
  · intro x hx
    exact le_antisymm (hle x hx) (neg_nonpos.mp (hge x hx))
  · have hdneg : deriv (fun x => -f x) = fun x => -deriv f x := funext (fun x => deriv.neg)
    have hd2 : deriv (fun t => -deriv f t) x = -deriv (deriv f) x := deriv.neg
    rw [hdneg, hd2, hdd x hx]
    simp

end GiantVortex
end
