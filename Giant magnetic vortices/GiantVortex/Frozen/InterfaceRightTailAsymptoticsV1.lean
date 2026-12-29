module

import GiantVortex.Internal.InterfaceRightTailAsymptoticsProviderV1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Compactness.Compact
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1

/-!
# Right interface tail asymptotics

Complete joint statement of manuscript prop:righttail.
The pair is the canonical affinely normalized interface characterized by
`interfaceOrbit_characterization` on the full carrier `(0,4)`.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex

/-- Both normalized interface tails have strictly positive leading coefficients,
all-order differentiated asymptotics, continuous coefficient families, and
compact-parameter uniform exponential bounds for every relative-remainder jet. -/
theorem interface_right_tail_asymptotics :
    ∃ G H : (Set.Ioo (0 : ℝ) 4) → ℝ,
      (∀ β : Set.Ioo (0 : ℝ) 4, 0 < G β ∧ 0 < H β) ∧
      Continuous G ∧ Continuous H ∧
      (∀ β : Set.Ioo (0 : ℝ) 4, ∀ k : ℕ,
        Tendsto
          (fun y : ℝ =>
            iteratedDeriv k (interfaceOrbit β).2 y /
              ((-Real.sqrt (2 : ℝ)) ^ k * G β *
                Real.exp (-Real.sqrt (2 : ℝ) * y)))
          atTop (𝓝 (1 : ℝ)) ∧
        Tendsto
          (fun y : ℝ =>
            iteratedDeriv k (fun t : ℝ => 1 - (interfaceOrbit β).1 t) y /
              ((-Real.sqrt (2 * (β : ℝ))) ^ k * H β *
                Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)))
          atTop (𝓝 (1 : ℝ))) ∧
      (∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact (closure J) →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ k : ℕ, ∃ C Y : ℝ, 0 < C ∧
            ∀ β ∈ J, ∀ j : ℕ, j ≤ k → ∀ y : ℝ, Y ≤ y →
              |iteratedDeriv j
                  (fun t : ℝ =>
                    (interfaceOrbit β).2 t /
                      (G β * Real.exp (-Real.sqrt (2 : ℝ) * t)) - 1) y| +
                |iteratedDeriv j
                  (fun t : ℝ =>
                    (1 - (interfaceOrbit β).1 t) /
                      (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * t)) - 1) y| ≤
                C * Real.exp (-δ * y)) :=

by
  exact GiantVortex.Internal.interface_right_tail_asymptotics_v1

end GiantVortex

end

