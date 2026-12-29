module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalGaussian

@[expose] def weight {a b : ℝ} (ha : -1 < a) (c p : ℝ) : C(Icc a b, ℝ) :=
  ⟨fun x => (1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - a ^ 2)), by
    have hbase : Continuous (fun x : Icc a b => 1 + (x : ℝ)) :=
      continuous_const.add continuous_subtype_val
    exact (hbase.rpow_const (fun x => Or.inl
      (ne_of_gt (by linarith only [ha, x.property.1] : 0 < 1 + (x : ℝ))))).mul
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_subtype_val.pow 2).sub continuous_const)))⟩

end GiantVortex.IntervalGaussian
end
