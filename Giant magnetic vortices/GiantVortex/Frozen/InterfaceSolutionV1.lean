module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- The classical normalized boundary value problem in eq:interface,
eq:interfaceleft, and eq:interfaceright. This is a literal predicate on
profiles; it does not assume existence, uniqueness, or monotonicity. -/
@[expose] def InterfaceSolution (β : Set.Ioo (0 : ℝ) 4) (U : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContDiff ℝ 2 U.1 ∧
  ContDiff ℝ 2 U.2 ∧
  (∀ y : ℝ,
    deriv (deriv U.1) y = U.2 y ^ 2 * U.1 y + (β : ℝ) * U.1 y * (U.1 y ^ 2 - 1)) ∧
  (∀ y : ℝ, deriv (deriv U.2) y = 2 * U.2 y * U.1 y ^ 2) ∧
  Tendsto U.1 atBot (𝓝 0) ∧
  Tendsto (fun y : ℝ => U.2 y + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) ∧
  Tendsto U.1 atTop (𝓝 1) ∧
  Tendsto U.2 atTop (𝓝 0)

end GiantVortex

end
