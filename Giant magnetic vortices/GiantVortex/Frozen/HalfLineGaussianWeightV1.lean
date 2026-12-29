module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Literal weighted C¹ semantics on the closed half-line. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

@[expose] def weight {a : ℝ} (ha : -1 < a) (c p : ℝ) : C(Ici a, ℝ) :=
  ⟨fun x => (1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - a ^ 2)), by
    have hbase : Continuous (fun x : Ici a => 1 + (x : ℝ)) :=
      continuous_const.add continuous_subtype_val
    exact (hbase.rpow_const (fun x => Or.inl
      (ne_of_gt (by linarith only [ha, (show a ≤ (x : ℝ) from x.property)] :
        0 < 1 + (x : ℝ))))).mul
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_subtype_val.pow 2).sub continuous_const)))⟩

end GiantVortex.HalfLineGaussian
end
