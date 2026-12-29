module

import GiantVortex.Internal.LeftEndpointResidualProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Fin.VecNotation

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Corollary 10.9: the actual left Cauchy trace has a uniformly small
component transverse to the recessive Jacobi line. The Euclidean distance is
the manuscript's orthogonal-projection norm, independently of its coordinates.
The constant and vanishing sequence precede all couplings and minimizers. -/
theorem left_endpoint_residual :
    let leftData : Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β K => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ, Tendsto (fun y : ℝ => U.1 y /
          (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ C : ℝ, 0 < C ∧ ∃ ε : ℕ → ℝ,
          (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
              ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let Φ : ℝ → ℝ := fun y => U.1 (R + y)
                let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
                let Cminus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
                  Φ (-K) - (interfaceOrbit β).1 (-K),
                  Γ (-K) - (interfaceOrbit β).2 (-K),
                  deriv Φ (-K) - deriv (interfaceOrbit β).1 (-K),
                  deriv Γ (-K) - deriv (interfaceOrbit β).2 (-K)]
                Metric.infDist Cminus ((WithLp.toLp 2) '' leftData β K) ≤
                  C / R + ε n * ‖Cminus‖ :=

by
  exact GiantVortex.Internal.left_endpoint_residual_v1

end GiantVortex
end

