module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Compactness.Compact

import GiantVortex.Internal.InterfaceUniformTailsProviderV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1

public section

namespace GiantVortex

/-- Uniform endpoint estimates and weighted C^k continuity for the canonical
affinely normalized interface, for every compactly contained parameter set in (0,4).
The derivative degree depends only on the order; the positive rate depends
only on the compact parameter set and is shared by all derivative orders. -/
theorem interface_uniform_tails :
    ∃ N : ℕ → ℕ,
      ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact (closure J) →
        ∃ c : ℝ, 0 < c ∧
          (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
            ∀ β ∈ J,
              (∀ y : ℝ, y ≤ -1 →
                |iteratedDeriv k (interfaceOrbit β).1 y| +
                    |iteratedDeriv k
                      (fun t : ℝ => (interfaceOrbit β).2 t +
                        Real.sqrt (β : ℝ) * t) y| ≤
                  C * Real.sqrt (1 + y ^ 2) ^ (N k) * Real.exp (-c * y ^ 2)) ∧
              (∀ y : ℝ, 1 ≤ y →
                |iteratedDeriv k (fun t : ℝ => 1 - (interfaceOrbit β).1 t) y| +
                    |iteratedDeriv k (interfaceOrbit β).2 y| ≤
                  C * Real.exp (-c * y))) ∧
          (∀ k : ℕ, ∀ c' : ℝ, 0 < c' → c' < c →
            ∀ β ∈ J, ∀ ε : ℝ, 0 < ε →
              ∃ δ : ℝ, 0 < δ ∧
                ∀ β' ∈ J, |(β' : ℝ) - (β : ℝ)| < δ →
                  (∀ j : ℕ, j ≤ k → ∀ y : ℝ, y ≤ 0 →
                    Real.exp (c' * y ^ 2) *
                      (|iteratedDeriv j (interfaceOrbit β').1 y -
                          iteratedDeriv j (interfaceOrbit β).1 y| +
                        |iteratedDeriv j
                            (fun t : ℝ => (interfaceOrbit β').2 t +
                              Real.sqrt (β' : ℝ) * t) y -
                          iteratedDeriv j
                            (fun t : ℝ => (interfaceOrbit β).2 t +
                              Real.sqrt (β : ℝ) * t) y|) < ε) ∧
                  (∀ j : ℕ, j ≤ k → ∀ y : ℝ, 0 ≤ y →
                    Real.exp (c' * y) *
                      (|iteratedDeriv j
                            (fun t : ℝ => 1 - (interfaceOrbit β').1 t) y -
                          iteratedDeriv j
                            (fun t : ℝ => 1 - (interfaceOrbit β).1 t) y| +
                        |iteratedDeriv j (interfaceOrbit β').2 y -
                          iteratedDeriv j (interfaceOrbit β).2 y|) < ε)) :=

by exact GiantVortex.Internal.interface_uniform_tails_v1

end GiantVortex

end

