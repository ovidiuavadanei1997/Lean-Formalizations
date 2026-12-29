module

public import GiantVortex.IntervalH2Traces
import Mathlib.Tactic.FinCases

/-! Strong C¹ convergence gives the actual four-coordinate endpoint convergence. -/

noncomputable section
public section
open Set Filter Topology
namespace GiantVortex.IntervalH2Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {a b : ℝ}

/-- Convergence is in the Euclidean trace norm and in the manuscript's coordinate order. -/
theorem tendsto_euclideanTrace_of_representatives (hab : a < b) (x : Icc a b)
    {u : ℕ → IntervalH2 E a b} {v : IntervalH2 E a b}
    (h0 : Tendsto (fun n => representative hab 0 (u n)) atTop (𝓝 (representative hab 0 v)))
    (h1 : Tendsto (fun n => representative hab 1 (u n)) atTop (𝓝 (representative hab 1 v))) :
    Tendsto (fun n => euclideanTrace hab x (u n)) atTop (𝓝 (euclideanTrace hab x v)) := by
  have hc (i j : Fin 2)
      (hi : Tendsto (fun n => representative hab i (u n)) atTop (𝓝 (representative hab i v))) :
      Tendsto (fun n => representative hab i (u n) x j) atTop (𝓝 (representative hab i v x j)) :=
    ((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j).comp (ContinuousMap.evalCLM ℝ x)).continuous.tendsto
      (representative hab i v)).comp hi)
  have hv : Tendsto (fun n => ![representative hab 0 (u n) x 0, representative hab 0 (u n) x 1,
      representative hab 1 (u n) x 0, representative hab 1 (u n) x 1]) atTop
      (𝓝 (![representative hab 0 v x 0, representative hab 0 v x 1,
        representative hab 1 v x 0, representative hab 1 v x 1] : Fin 4 → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hc 0 0 h0
    · exact hc 0 1 h0
    · exact hc 1 0 h1
    · exact hc 1 1 h1
  simpa only [euclideanTrace_apply, Function.comp_def] using
    ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).tendsto _).comp hv

end GiantVortex.IntervalH2Analysis
end
