module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reflection exchanges the physical half-open tail and the positive radial interval. -/

public section
open Set
namespace GiantVortex.ReflectedIntervalJets

theorem radial_mem {K R u : ℝ} (hu : u ∈ Ioc 0 (R - K)) : R - u ∈ Ico K R := by
  constructor <;> linarith [hu.1, hu.2]

theorem tail_mem {K R x : ℝ} (hx : x ∈ Ico K R) : R - x ∈ Ioc 0 (R - K) := by
  constructor <;> linarith [hx.1, hx.2]

theorem hasDerivWithinAt_reflect {K R u v : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivWithinAt f v (Ico K R) (R - u)) :
    HasDerivWithinAt (fun t => f (R - t)) (-v) (Ioc 0 (R - K)) u := by
  have h := hf.comp u ((hasDerivAt_id u).const_sub R).hasDerivWithinAt
    (fun _ ht => radial_mem ht)
  simpa only [Function.comp_def, mul_neg, mul_one] using h

theorem hasDerivAt_reflect {R u v : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f v (R - u)) :
    HasDerivAt (fun t => f (R - t)) (-v) u := by
  simpa only [Function.comp_def, mul_neg, mul_one] using
    hf.comp u ((hasDerivAt_id u).const_sub R)

end GiantVortex.ReflectedIntervalJets
end
