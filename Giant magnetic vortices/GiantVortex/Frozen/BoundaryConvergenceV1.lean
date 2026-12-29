module

import GiantVortex.Internal.BoundaryConvergenceProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.IntervalH2V1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

/-- Theorem 10.12. Joint H² and integrated density estimates on every fixed window, uniformly on compact coupling intervals. -/
theorem boundary_convergence :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            ∃ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M,
              V.val 0 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) ∧
              V.val 1 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) ∧
              ‖V.val‖ ≤ C / R
                ∧ let e := fun (u v : ℝ → ℝ) y =>
                    (deriv u y)^2 + (1/2 : ℝ) * (deriv v y)^2 + (v y)^2 * (u y)^2 +
                      ((β : ℝ)/2) * (1-(u y)^2)^2
                  IntegrableOn (e Φ Γ) (Icc (-M) M) ∧ IntegrableOn (e f g) (Icc (-M) M) ∧
                  |(∫ y in Icc (-M) M, e Φ Γ y) - (∫ y in Icc (-M) M, e f g y)| ≤ C / R :=

by exact GiantVortex.Internal.boundary_convergence_v1

end GiantVortex
end

