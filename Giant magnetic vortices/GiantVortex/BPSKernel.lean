module

public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.SpecialFunctions.Exp
import GiantVortex.BPSZeroSquares
import GiantVortex.BPSStable

/-! Lemma 3.8, using the BPS square completion and the translation line. -/
public section
open Filter
open scoped Topology
namespace GiantVortex.BPS

theorem interface_bps_kernel
    (β : Set.Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1)
    (V : (ℝ → ℝ) × (ℝ → ℝ))
    (hV : InterfaceJacobiSolution β V)
    (hleft : ∃ A : ℝ,
      Tendsto (fun y : ℝ => V.1 y / Real.exp (-(y ^ 2) / 2))
        atBot (𝓝 A))
    (hnormalized :
      Tendsto V.2 atBot (𝓝 0) ∧
      Tendsto (deriv V.2) atBot (𝓝 0))
    (hright :
      Tendsto V.1 atTop (𝓝 0) ∧
      Tendsto V.2 atTop (𝓝 0)) :
    V = (0, 0) := by
  have hs := linearized_equations β hβ V hV hleft hnormalized hright
  exact zero_of_linearized β hβ V hV hs hnormalized.1 hright

end GiantVortex.BPS
end
