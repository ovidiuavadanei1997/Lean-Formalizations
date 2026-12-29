module

import GiantVortex.Internal.BoundaryResidualProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.IntervalH1V1
public import GiantVortex.Frozen.IntervalH2V1
public import GiantVortex.Frozen.InterfaceJacobiPotentialV1
public import GiantVortex.Frozen.InterfaceNonlinearRemainderV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 10.1: the actual boundary difference equation, uniform H¹ residual,
and nonlinear H²-unit-ball estimate with its L² difference factor. -/
theorem boundary_residual :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        (∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let Φ := fun y => U.1 (R + y)
          let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
          let z := fun y => (WithLp.toLp 2 ![
            Φ y - (interfaceOrbit β).1 y, Γ y - (interfaceOrbit β).2 y] :
              EuclideanSpace ℝ (Fin 2))
          let rgeom := fun y => (WithLp.toLp 2 ![
            -(R + y)⁻¹ * deriv Φ y,
            -(R + y)⁻¹ * deriv Γ y + ((R + y)⁻¹) ^ 2 * Γ y] :
              EuclideanSpace ℝ (Fin 2))
          2 ≤ R ∧ 2 * L ≤ R ∧
          (∀ y ∈ Icc (-L) L,
            (WithLp.toLp 2 ![
              deriv (deriv (fun t => Φ t - (interfaceOrbit β).1 t)) y,
              deriv (deriv (fun t => Γ t - (interfaceOrbit β).2 t)) y] :
                EuclideanSpace ℝ (Fin 2)) - interfaceJacobiPotential β y (z y) =
              rgeom y + interfaceNonlinearRemainder β y (z y)) ∧
          ∃ rH1 : IntervalH1 (EuclideanSpace ℝ (Fin 2)) (-L) L,
            rH1.val 0 =ᵐ[volume.restrict (Icc (-L) L)] rgeom ∧
            rH1.val 1 =ᵐ[volume.restrict (Icc (-L) L)]
              (fun y => (WithLp.toLp 2 ![
                ((R + y)⁻¹) ^ 2 * deriv Φ y - (R + y)⁻¹ * deriv (deriv Φ) y,
                -(R + y)⁻¹ * deriv (deriv Γ) y +
                  2 * ((R + y)⁻¹) ^ 2 * deriv Γ y - 2 * ((R + y)⁻¹) ^ 3 * Γ y] :
                    EuclideanSpace ℝ (Fin 2))) ∧
            ‖rH1.val‖ ≤ C / R) ∧
        (∀ β : Ioo (0 : ℝ) 4, β ∈ J →
          ∀ V W : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-L) L,
          ‖V.val‖ ≤ 1 → ‖W.val‖ ≤ 1 →
          ∃ qV qW : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Icc (-L) L)),
            qV =ᵐ[volume.restrict (Icc (-L) L)]
              (fun y => interfaceNonlinearRemainder β y (V.val 0 y)) ∧
            qW =ᵐ[volume.restrict (Icc (-L) L)]
              (fun y => interfaceNonlinearRemainder β y (W.val 0 y)) ∧
            ‖qV - qW‖ ≤ C * (‖V.val‖ + ‖W.val‖) * ‖V.val 0 - W.val 0‖) :=

by exact GiantVortex.Internal.boundary_residual_v1

end GiantVortex
end

