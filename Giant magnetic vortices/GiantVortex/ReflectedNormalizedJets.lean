module

public import GiantVortex.ReflectedIntervalJets
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Ring

/-! Classical jets of the literal reflected normalized branch. -/

public section
open Set
namespace GiantVortex.ReflectedNormalizedJets

theorem first {f fp : ℝ → ℝ} {R c x : ℝ}
    (hf : HasDerivAt f (fp (R - x)) (R - x)) :
    HasDerivAt (fun t => f (R - t) / c) (-fp (R - x) / c) x :=
  (ReflectedIntervalJets.hasDerivAt_reflect hf).div_const c

theorem second {f fp V : ℝ → ℝ} {R c x : ℝ}
    (hfp : HasDerivAt fp (V (R - x) * f (R - x)) (R - x)) :
    HasDerivAt (fun t => -fp (R - t) / c)
      (V (R - x) * (f (R - x) / c)) x := by
  convert ((ReflectedIntervalJets.hasDerivAt_reflect hfp).neg.div_const c) using 1
  ring

theorem continuous_value {f fp : ℝ → ℝ} {K R c : ℝ}
    (hf : ∀ u ∈ Ioc 0 (R - K), HasDerivAt f (fp u) u) :
    Continuous (fun x : Ico K R => f (R - (x : ℝ)) / c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (first (hf _ (ReflectedIntervalJets.tail_mem x.property))).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem continuous_first_jet {f fp V : ℝ → ℝ} {K R c : ℝ}
    (hfp : ∀ u ∈ Ioc 0 (R - K), HasDerivAt fp (V u * f u) u) :
    Continuous (fun x : Ico K R => -fp (R - (x : ℝ)) / c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (second (hfp _ (ReflectedIntervalJets.tail_mem x.property))).continuousAt.comp
    continuous_subtype_val.continuousAt

end GiantVortex.ReflectedNormalizedJets
end
