module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- The literal classical CHMO boundary-value problem, with no affine
intercept, sign, monotonicity, germ or constructed-orbit condition added. -/
@[expose] def CHMOSolution
    (κ : Set.Ioo (0 : ℝ) (Real.sqrt 2))
    (U : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContDiff ℝ 2 U.1 ∧
  ContDiff ℝ 2 U.2 ∧
  (∀ X : ℝ,
    deriv (deriv U.1) X = (κ : ℝ) ^ 2 * U.1 X * (U.1 X ^ 2 - 1 + U.2 X ^ 2)) ∧
  (∀ X : ℝ,
    deriv (deriv U.2) X = U.1 X ^ 2 * U.2 X) ∧
  Tendsto U.1 atBot (𝓝 1) ∧
  Tendsto U.2 atBot (𝓝 0) ∧
  Tendsto U.1 atTop (𝓝 0) ∧
  Tendsto (deriv U.2) atTop (𝓝 (1 / Real.sqrt 2))

end GiantVortex

end
