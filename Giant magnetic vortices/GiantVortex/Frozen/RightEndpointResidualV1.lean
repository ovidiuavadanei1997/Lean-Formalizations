module

import GiantVortex.Internal.RightEndpointResidualProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.InterfaceRightDataV1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Corollary 10.10. The distance of the physical right trace difference
to the decaying Jacobi plane is the Euclidean norm of its transverse
projection. The constant and vanishing sequence work for all couplings
in the compact interval and every radial energy minimizer. -/
theorem right_endpoint_residual :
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
                let Cplus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
                  Φ K - (interfaceOrbit β).1 K,
                  Γ K - (interfaceOrbit β).2 K,
                  deriv Φ K - deriv (interfaceOrbit β).1 K,
                  deriv Γ K - deriv (interfaceOrbit β).2 K]
                Metric.infDist Cplus ((WithLp.toLp 2) '' interfaceRightData β K) ≤
                  C / R + ε n * ‖Cplus‖ :=

by exact GiantVortex.Internal.right_endpoint_residual_v1

end GiantVortex
end

