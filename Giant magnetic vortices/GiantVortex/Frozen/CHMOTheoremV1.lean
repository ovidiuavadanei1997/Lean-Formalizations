module

import GiantVortex.Internal.CHMOTheoremProviderV1
public import GiantVortex.Frozen.CHMOSolutionV1

public section

open Filter
open scoped Topology

namespace GiantVortex

/-- The CHMO transition exists for every source coupling. Any two raw
classical competitors differ by one common translation of both components;
each prescribed real affine intercept has exactly one such pair; and every
raw solution satisfies all six printed strict inequalities. -/
theorem chmo_transition_layer :
    ∀ κ : Set.Ioo (0 : ℝ) (Real.sqrt 2),
      (∃ U : (ℝ → ℝ) × (ℝ → ℝ), CHMOSolution κ U) ∧
      (∀ U V : (ℝ → ℝ) × (ℝ → ℝ),
        CHMOSolution κ U → CHMOSolution κ V →
          ∃ s : ℝ, ∀ X : ℝ,
            U.1 X = V.1 (X + s) ∧ U.2 X = V.2 (X + s)) ∧
      (∀ c : ℝ, ∃! U : (ℝ → ℝ) × (ℝ → ℝ),
        CHMOSolution κ U ∧
          Tendsto (fun X : ℝ => U.2 X - X / Real.sqrt 2) atTop (𝓝 c)) ∧
      (∀ U : (ℝ → ℝ) × (ℝ → ℝ), CHMOSolution κ U →
        ∀ X : ℝ,
          0 < U.1 X ∧ U.1 X < 1 ∧ deriv U.1 X < 0 ∧
            0 < U.2 X ∧ 0 < deriv U.2 X ∧ 0 < deriv (deriv U.2) X) :=

by exact GiantVortex.Internal.chmo_transition_layer_v1

end GiantVortex

end

