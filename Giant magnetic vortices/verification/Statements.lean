module
import GiantVortex
import GiantVortex.Frozen.InterfaceSolutionV1
import GiantVortex.Frozen.InterfaceTheoremV1
import GiantVortex.Internal.InterfaceProviderV1
import GiantVortex.Frozen.InterfaceOrbitV1
import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
import GiantVortex.Internal.InterfaceOrbitCharacterizationProviderV1
import GiantVortex.Frozen.BoundedInterfaceKernelV1
import GiantVortex.Internal.BoundedInterfaceKernelProviderV1
import GiantVortex.Frozen.InterfaceUniformTailsV1
import GiantVortex.Internal.InterfaceUniformTailsProviderV1
import GiantVortex.Frozen.CHMOSolutionV1
import GiantVortex.Frozen.CHMOTheoremV1
import GiantVortex.Internal.CHMOTheoremProviderV1
import GiantVortex.Frozen.InterfaceJacobiSolutionV1
import GiantVortex.Frozen.InterfaceRightDataV1
import GiantVortex.Frozen.InterfaceRightStableV1
import GiantVortex.Internal.InterfaceRightStableProviderV1
import GiantVortex.Frozen.InterfaceBPSKernelV1
import GiantVortex.Internal.InterfaceBPSKernelProviderV1
import GiantVortex.Frozen.WeberModelWellDefinedV1
import GiantVortex.Internal.WeberModelWellDefinedProviderV1
import GiantVortex.Frozen.SurfaceEnergyLimitWellDefinedV1
import GiantVortex.PlanarSurfaceLimitWellDefinedness
import GiantVortex.Frozen.WeberModelScalarWellDefinedV1
import GiantVortex.WeberModelClosedTailScalarInterface
import GiantVortex.Frozen.SurfaceEnergyV1
import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
import GiantVortex.Internal.SurfaceEnergyCharacterizationProviderV1
import GiantVortex.Frozen.CutoffCancellationV1
import GiantVortex.Internal.CutoffCancellationProviderV1
import GiantVortex.Frozen.ScalingVirialV1
import GiantVortex.Internal.ScalingVirialProviderV1
import GiantVortex.Frozen.InterfaceRightTailAsymptoticsV1
import GiantVortex.Internal.InterfaceRightTailAsymptoticsProviderV1
import GiantVortex.Frozen.WeberMatchingV1
import GiantVortex.Internal.WeberMatchingProviderV1
import GiantVortex.Frozen.InterfaceLeftLineV1
import GiantVortex.Internal.InterfaceLeftLineProviderV1
import GiantVortex.Frozen.InterfaceTransferExistsUniqueV1
import GiantVortex.Internal.InterfaceTransferExistsUniqueProviderV1
import GiantVortex.Frozen.InterfaceTransferV1
import GiantVortex.Frozen.InterfaceTransferCharacterizationV1
import GiantVortex.Internal.InterfaceTransferCharacterizationProviderV1
import GiantVortex.Frozen.InterfaceMatchingV1
import GiantVortex.Internal.InterfaceMatchingProviderV1
import GiantVortex.Frozen.IntervalH2V1
import GiantVortex.Frozen.InterfaceJacobiPotentialV1
import GiantVortex.Frozen.IntervalH2RepresentativeExistenceV1
import GiantVortex.Internal.IntervalH2RepresentativeExistenceProviderV1
import GiantVortex.Frozen.InterfaceFiniteWindowEstimateV1
import GiantVortex.Internal.InterfaceFiniteWindowEstimateProviderV1
import GiantVortex.Frozen.InterfaceNonlinearRemainderV1
import GiantVortex.Frozen.IntervalH1V1
import GiantVortex.Frozen.RadialAdmissibleV1
import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.Frozen.RadialMagneticRadiusExistenceV1
import GiantVortex.Internal.RadialMagneticRadiusExistenceProviderV1
import GiantVortex.Frozen.RadialMagneticRadiusV1
import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import GiantVortex.Internal.RadialMagneticRadiusCharacterizationProviderV1
import GiantVortex.Frozen.BoundaryResidualV1
import GiantVortex.Internal.BoundaryResidualProviderV1
import GiantVortex.Frozen.CoreGaussianBarrierV1
import GiantVortex.Internal.CoreGaussianBarrierProviderV1
import GiantVortex.Frozen.CoarseRadiusLocalizationV1
import GiantVortex.Internal.CoarseRadiusLocalizationProviderV1
import GiantVortex.Frozen.CoreClearingOutV1
import GiantVortex.Internal.CoreClearingOutProviderV1
import GiantVortex.Frozen.FixedWindowMagneticV1
import GiantVortex.Internal.FixedWindowMagneticProviderV1
import GiantVortex.Frozen.FixedCoreClearingOutV1
import GiantVortex.Internal.FixedCoreClearingOutProviderV1
import GiantVortex.Frozen.RightEndpointCompactV1
import GiantVortex.Internal.RightEndpointCompactProviderV1
import GiantVortex.Frozen.QualitativeBoundaryV1
import GiantVortex.Internal.QualitativeBoundaryProviderV1
import GiantVortex.Frozen.FiniteWeberFrameV1
import GiantVortex.Internal.FiniteWeberFrameProviderV1
import GiantVortex.Frozen.TrueOverlapEstimatesV1
import GiantVortex.Internal.TrueOverlapEstimatesProviderV1
import GiantVortex.Frozen.RecessiveSelectionV1
import GiantVortex.Internal.RecessiveSelectionProviderV1
import GiantVortex.Frozen.CoreWKBV1
import GiantVortex.Internal.CoreWKBProviderV1
import GiantVortex.Frozen.LeftProjectionV1
import GiantVortex.Internal.LeftProjectionProviderV1
import GiantVortex.Frozen.LeftCoefficientMatchingV1
import GiantVortex.Internal.LeftCoefficientMatchingProviderV1
import GiantVortex.Frozen.RegularOriginWellDefinedV1
import GiantVortex.Internal.RegularOriginWellDefinedProviderV1
import GiantVortex.Frozen.RegularOriginRiccatiBoundsV1
import GiantVortex.Internal.RegularOriginRiccatiBoundsProviderV1
import GiantVortex.Frozen.RegularOriginWindowCoefficientsV1
import GiantVortex.Internal.RegularOriginWindowCoefficientsProviderV1
import GiantVortex.Frozen.PreliminaryRadiusLocalizationV1
import GiantVortex.Internal.PreliminaryRadiusLocalizationProviderV1
import GiantVortex.Frozen.RegularOriginComparisonV1
import GiantVortex.Internal.RegularOriginComparisonProviderV1
import GiantVortex.Frozen.IntervalContinuousPairV1
import GiantVortex.Frozen.IntervalJetSubmoduleV1
import GiantVortex.Frozen.IntervalJetCarrierV1
import GiantVortex.Frozen.IntervalJetValueV1
import GiantVortex.Frozen.IntervalJetVelocityV1
import GiantVortex.Frozen.IntervalWeightedQuotientV1
import GiantVortex.Frozen.IntervalSourceNormV1
import GiantVortex.Frozen.IntervalJetNormV1
import GiantVortex.Frozen.IntervalGaussianWeightV1
import GiantVortex.Frozen.IntervalGaussianDerivativeWeightV1
import GiantVortex.Frozen.IntervalGaussianSourceNormV1
import GiantVortex.Frozen.IntervalGaussianJetNormV1
import GiantVortex.Frozen.RegularOriginMixedGreenV1
import GiantVortex.Internal.RegularOriginMixedGreenProviderV1
import GiantVortex.Frozen.HalfLineWeightedPairV1
import GiantVortex.Frozen.HalfLineWeightedJetSubmoduleV1
import GiantVortex.Frozen.HalfLineWeightedJetCarrierV1
import GiantVortex.Frozen.HalfLineWeightedJetValueV1
import GiantVortex.Frozen.HalfLineWeightedJetVelocityV1
import GiantVortex.Frozen.HalfLineGaussianWeightV1
import GiantVortex.Frozen.HalfLineGaussianDerivativeWeightV1
import GiantVortex.Frozen.NonlinearLeftTraceChartV1
import GiantVortex.Internal.NonlinearLeftTraceChartProviderV1
import GiantVortex.Frozen.PhysicalEndpointDiscrepancyV1
import GiantVortex.Internal.PhysicalEndpointDiscrepancyProviderV1
import GiantVortex.Frozen.PhysicalNoGrowingChartV1
import GiantVortex.Internal.PhysicalNoGrowingChartProviderV1
import GiantVortex.Frozen.LeftEndpointResidualV1
import GiantVortex.Internal.LeftEndpointResidualProviderV1
import GiantVortex.Frozen.ExteriorEntryV1
import GiantVortex.Internal.ExteriorEntryProviderV1
import GiantVortex.Frozen.ModifiedBesselIV1
import GiantVortex.Frozen.ModifiedBesselKV1
import GiantVortex.Frozen.ExteriorMagneticDecayV1
import GiantVortex.Frozen.ExteriorMagneticGrowthV1
import GiantVortex.Frozen.ExteriorScalarDecayV1
import GiantVortex.Frozen.ExteriorScalarGrowthV1
import GiantVortex.Frozen.ExteriorMagneticGreenV1
import GiantVortex.Frozen.ExteriorScalarGreenV1
import GiantVortex.Frozen.ExteriorMagneticCoefficientV1
import GiantVortex.Frozen.ExteriorScalarCoefficientV1
import GiantVortex.Frozen.ExteriorC2SpaceV1
import GiantVortex.Frozen.ExteriorMagneticRawV1
import GiantVortex.Frozen.ExteriorBesselCoefficientsV1
import GiantVortex.Frozen.ExteriorEquationsV1
import GiantVortex.Frozen.ExteriorVolterraRelationV1
import GiantVortex.Frozen.ExteriorBesselV1
import GiantVortex.Internal.ExteriorBesselProviderV1
import GiantVortex.Frozen.SaturatingBesselComparisonV1
import GiantVortex.Internal.SaturatingBesselComparisonProviderV1
import GiantVortex.Frozen.RightTailManifoldV1
import GiantVortex.Internal.RightTailManifoldProviderV1
import GiantVortex.Frozen.RightEndpointResidualV1
import GiantVortex.Internal.RightEndpointResidualProviderV1
import GiantVortex.Frozen.FixedWindowQuantRateV1
import GiantVortex.Internal.FixedWindowQuantRateProviderV1
import GiantVortex.Frozen.BoundaryConvergenceV1
import GiantVortex.Internal.BoundaryConvergenceProviderV1
import GiantVortex.Frozen.ExactReducedDensitiesV1
import GiantVortex.Internal.ExactReducedDensitiesProviderV1
import GiantVortex.Frozen.CoreCaccioppoliV1
import GiantVortex.Internal.CoreCaccioppoliProviderV1
import GiantVortex.Frozen.BulkExpansionV1
import GiantVortex.Internal.BulkExpansionProviderV1
import GiantVortex.Frozen.PreliminaryBoundaryExteriorV1
import GiantVortex.Internal.PreliminaryBoundaryExteriorProviderV1
import GiantVortex.Frozen.LeftQuantTailPropagationV1
import GiantVortex.Internal.LeftQuantTailPropagationProviderV1
import GiantVortex.Frozen.RightQuantTailPropagationV1
import GiantVortex.Internal.RightQuantTailPropagationProviderV1
import GiantVortex.Frozen.BoundaryExteriorEnergyV1
import GiantVortex.Internal.BoundaryExteriorEnergyProviderV1
import GiantVortex.Frozen.EnergyReductionV1
import GiantVortex.Internal.EnergyReductionProviderV1
import GiantVortex.Frozen.SharpLocalizationV1
import GiantVortex.Internal.SharpLocalizationProviderV1
import GiantVortex.Frozen.RadialMinimizerExistenceV1
import GiantVortex.Internal.RadialMinimizerExistenceProviderV1
import GiantVortex.Frozen.MainAsymptoticsV1
import GiantVortex.Internal.MainAsymptoticsProviderV1
import GiantVortex.Frozen.AsymptoticShapeV1
import GiantVortex.Internal.AsymptoticShapeProviderV1
section

open Filter
open scoped Topology

namespace GiantVortex

example (β : ℝ) (hβ₀ : 0 < β) (hβ₄ : β < 4) :
    ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution ⟨β, hβ₀, hβ₄⟩ U ∧
      (∀ V : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution ⟨β, hβ₀, hβ₄⟩ V → V = U) ∧
      (∀ y : ℝ,
        0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧
        0 < U.2 y ∧ -Real.sqrt β < deriv U.2 y ∧ deriv U.2 y < 0 ∧
        0 < deriv (deriv U.2) y) ∧
      (∀ y : ℝ,
        (deriv U.1 y) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 y) ^ 2 =
          U.2 y ^ 2 * U.1 y ^ 2 + (β / 2) * (1 - U.1 y ^ 2) ^ 2) :=

by exact _root_.GiantVortex.interface_exists_unique β hβ₀ hβ₄

end GiantVortex

end

section

namespace GiantVortex

example (β : Set.Ioo (0 : ℝ) 4) :
    (∀ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution β U ↔ U = interfaceOrbit β) ∧
    (∀ y : ℝ,
      0 < (interfaceOrbit β).1 y ∧ (interfaceOrbit β).1 y < 1 ∧
      0 < deriv (interfaceOrbit β).1 y ∧ 0 < (interfaceOrbit β).2 y ∧
      -Real.sqrt (β : ℝ) < deriv (interfaceOrbit β).2 y ∧
      deriv (interfaceOrbit β).2 y < 0 ∧
      0 < deriv (deriv (interfaceOrbit β).2) y) ∧
    (∀ y : ℝ,
      (deriv (interfaceOrbit β).1 y) ^ 2 +
        (1 / 2 : ℝ) * (deriv (interfaceOrbit β).2 y) ^ 2 =
      (interfaceOrbit β).2 y ^ 2 * (interfaceOrbit β).1 y ^ 2 +
        ((β : ℝ) / 2) * (1 - (interfaceOrbit β).1 y ^ 2) ^ 2) :=

by exact _root_.GiantVortex.interfaceOrbit_characterization β

end GiantVortex

end

section

open Filter
open scoped Topology

namespace GiantVortex

example :
    ∀ (β : Set.Ioo (0 : ℝ) 4) (V : (ℝ → ℝ) × (ℝ → ℝ)),
    ContDiff ℝ 2 V.1 → ContDiff ℝ 2 V.2 →
    (∀ y : ℝ, deriv (deriv V.1) y =
      ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) * V.1 y +
        2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * V.2 y) →
    (∀ y : ℝ, deriv (deriv V.2) y =
      4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * V.1 y +
        2 * (interfaceOrbit β).1 y ^ 2 * V.2 y) →
    (∃ M : ℝ, ∀ y : ℝ, |V.1 y| + |V.2 y| ≤ M) →
    (∃ a : ℝ, ∀ y : ℝ,
      V.1 y = a * deriv (interfaceOrbit β).1 y ∧
      V.2 y = a * deriv (interfaceOrbit β).2 y) ∧
    ((Tendsto V.2 atBot (𝓝 0) ∧ Tendsto (deriv V.2) atBot (𝓝 0)) →
      V = (0, 0)) :=

by exact _root_.GiantVortex.bounded_interface_kernel

end GiantVortex

end

section

namespace GiantVortex

example :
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

by exact _root_.GiantVortex.interface_uniform_tails

end GiantVortex

end

section

open Filter
open scoped Topology

namespace GiantVortex

example :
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

by exact _root_.GiantVortex.chmo_transition_layer

end GiantVortex

end

section

namespace GiantVortex

example :
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J → Set.OrdConnected J →
      ∃ Y₁ : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∃ H G : (β : J) →
          {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β.val U},
          let ZH : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(H β).val.1 y, (H β).val.2 y,
              deriv (H β).val.1 y, deriv (H β).val.2 y]
          let ZG : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(G β).val.1 y, (G β).val.2 y,
              deriv (G β).val.1 y, deriv (G β).val.2 y]
          (∀ β : J, ∀ Y : ℝ, Y₁ ≤ Y →
            LinearIndependent ℝ (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ)) ∧
            interfaceRightData β.val Y =
              (Submodule.span ℝ
                (Set.range (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ))) :
                  Set (Fin 4 → ℝ)) ∧
            Module.finrank ℝ
              (Submodule.span ℝ
                (Set.range (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ)))) = 2) ∧
          (∀ Y : ℝ, Y₁ ≤ Y →
            Continuous (fun β : J => ZH β Y) ∧
            Continuous (fun β : J => ZG β Y)) ∧
          (∀ β : J, ∀ y : ℝ, Y₁ ≤ y →
            let a : ℝ := Real.sqrt (2 * (β.val : ℝ))
            let b : ℝ := Real.sqrt 2
            (‖ZH β y - Real.exp (-a * y) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ +
                ‖deriv (ZH β) y +
                  (a * Real.exp (-a * y)) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ ≤
              C * Real.exp (-(a + c) * y)) ∧
            (‖ZG β y - Real.exp (-b * y) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ +
                ‖deriv (ZG β) y +
                  (b * Real.exp (-b * y)) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ ≤
              C * Real.exp (-(b + c) * y))) :=

by exact _root_.GiantVortex.interface_right_stable

end GiantVortex

end

section

open Filter
open scoped Topology

namespace GiantVortex

example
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
    V = (0, 0) :=

by exact _root_.GiantVortex.interface_bps_kernel β hβ V hV hleft hnormalized hright

end GiantVortex

end

section

open Filter
open scoped Topology

namespace GiantVortex

example (ν : Set.Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Set.Iic (-κ)
    (∃! U : ContinuousMap T (ℝ × ℝ),
      (∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).1)
          (U x).2 T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (U x).1) T (x : ℝ)) ∧
      Tendsto
        (fun x : T => (U x).1 /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (Filter.comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ U : ContinuousMap T (ℝ × ℝ),
      ((∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).1)
          (U x).2 T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-κ), min_le_right t (-κ)⟩).2)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * (U x).1) T (x : ℝ)) ∧
        Tendsto
          (fun x : T => (U x).1 /
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (Filter.comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      ∀ x : T, 0 < (U x).1) :=

by
  exact _root_.GiantVortex.weber_model_well_defined ν

end GiantVortex

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PlanarEnergyLimits

open PlanarEnergyLocal PlanarEnergyIntegrability

example (β : Set.Ioo (0 : ℝ) 4) :
    ∃! s : ℝ, Tendsto
      (fun L : ℝ =>
        (∫ y : ℝ in Ioi (-L),
          densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
            (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)) -
        (β : ℝ) * L) atTop (𝓝 s) :=

by
  exact _root_.GiantVortex.PlanarEnergyLimits.surface_limit_well_defined β

end GiantVortex.PlanarEnergyLimits

end

section

open Set Filter Asymptotics
open scoped Topology

namespace GiantVortex

example
    (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Iic (-κ)
    0 < κ ∧
    (∃! D : C(T, ℝ),
      (∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) T (x : ℝ)) ∧
      Tendsto
        (fun x : T => D x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ∧
    (∀ D : C(T, ℝ),
      ((∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) T (x : ℝ)) ∧
        Tendsto
          (fun x : T => D x /
            (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) →
      (∀ x : T, 0 < D x) ∧
      ((fun x : T => D x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
        =O[comap (fun x : T => (x : ℝ)) atBot]
          (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
      ((fun x : T =>
          deriv (fun t : ℝ => D ⟨min t (-κ), min_le_right t (-κ)⟩) (x : ℝ) /
            D x - (a / (x : ℝ) - (x : ℝ) / 2))
        =O[comap (fun x : T => (x : ℝ)) atBot]
          (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 3))) :=

by
  exact _root_.GiantVortex.weber_model_scalar_well_defined ν

end GiantVortex

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex

open PlanarEnergyLocal PlanarEnergyIntegrability

example
    (β : Set.Ioo (0 : ℝ) 4) :
    (∀ s : ℝ,
      Tendsto
        (fun L : ℝ =>
          (∫ y : ℝ in Ioi (-L),
            densityE (β : ℝ)
              ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
              (deriv (interfaceOrbit β).1 y)
              (deriv (interfaceOrbit β).2 y)) -
          (β : ℝ) * L) atTop (𝓝 s) ↔
        s = surfaceEnergy β) ∧
    surfaceEnergy β =
      ∫ y : ℝ,
        renorm (β : ℝ)
          (fun z : ℝ =>
            densityE (β : ℝ)
              ((interfaceOrbit β).1 z) ((interfaceOrbit β).2 z)
              (deriv (interfaceOrbit β).1 z)
              (deriv (interfaceOrbit β).2 z)) y :=

by
  exact _root_.GiantVortex.surfaceEnergy_characterization β

end GiantVortex

end

section

open Set MeasureTheory

namespace GiantVortex

open PlanarEnergyLocal

example
    (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ β ∈ J,
      let h := fun y : ℝ =>
        densityH (β : ℝ) ((interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).1 y)
      let j := fun y : ℝ =>
        densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y)
      ∀ n : ℕ, 1 ≤ n →
      ∀ R : ℝ, 0 < R →
      ∀ M : ℝ, 1 ≤ M →
        |((n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 4 * (R - M) ^ 2 +
            R * (∫ y : ℝ in Ioi (-M), h y) +
            (∫ y : ℝ in Ioi (-M), y * h y)) -
          ((n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 4 * R ^ 2 +
            surfaceEnergy β * R)| ≤
          B + B * R * Real.exp (-c * M ^ 2) ∧
        |(-2 * (n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 2 * (R - M) ^ 2 +
            2 * R * (∫ y : ℝ in Ioi (-M), j y) +
            2 * (∫ y : ℝ in Ioi (-M), y * j y)) -
          (-2 * (n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 2 * R ^ 2 +
            surfaceEnergy β * R)| ≤
          B + B * R * Real.exp (-c * M ^ 2) :=

by
  exact _root_.GiantVortex.cutoff_cancellation J hJ

end GiantVortex

end

section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace GiantVortex

example
    (n : ℕ) (hn : 1 ≤ n) (β : Ioo (0 : ℝ) 4) :
  let S : Set (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) :=
    {q |
      (∀ A B : ℝ, 0 < A → A ≤ B →
        MemLp q.1.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.1.2 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.2 2 (volume.restrict (Icc A B))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, q.1.1 r * deriv ψ r) = -(∫ r : ℝ, q.1.2 r * ψ r) ∧
        (∫ r : ℝ, q.2.1 r * deriv ψ r) = -(∫ r : ℝ, q.2.2 r * ψ r)) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ q.1.1 r ∧ 0 ≤ q.2.1 r) ∧
      Tendsto q.1.1 (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto q.2.1 (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto q.1.1 atTop (𝓝 1) ∧ Tendsto q.2.1 atTop (𝓝 0) ∧
      IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r * (q.1.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) (Ioi 0)}
  let E : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) → ℝ :=
    fun q => ∫ r in Ioi (0 : ℝ),
      (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2 + r * (q.1.2 r) ^ 2 +
      (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2 +
      (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2
  ∀ q : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))),
    q ∈ S → (∀ p ∈ S, E q ≤ E p) →
      (∫ r in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) =
        ∫ r in Ioi (0 : ℝ), (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2 :=

by
  exact _root_.GiantVortex.scaling_virial n hn β

end GiantVortex

end

section

open Set Filter
open scoped Topology

namespace GiantVortex

example :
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
  exact _root_.GiantVortex.interface_right_tail_asymptotics

end GiantVortex

end

section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace GiantVortex

example (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ :=
      1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Iic (-κ)
    let restrictScalar : ∀ (X Y : ℝ), X ≤ Y →
        C(Iic (-X), ℝ) → C(Iic (-Y), ℝ) :=
      fun X Y hXY f =>
        f.comp ⟨(fun x => ⟨(x : ℝ), le_trans x.property (neg_le_neg hXY)⟩),
          continuous_subtype_val.subtype_mk _⟩
    let restrictState : ∀ (X Y : ℝ), X ≤ Y →
        C(Iic (-X), ℝ × ℝ) → C(Iic (-Y), ℝ × ℝ) :=
      fun X Y hXY f =>
        f.comp ⟨(fun x => ⟨(x : ℝ), le_trans x.property (neg_le_neg hXY)⟩),
          continuous_subtype_val.subtype_mk _⟩
    let solution : ∀ (X : ℝ),
        C(Iic (-X), ℝ) → C(Iic (-X), ℝ × ℝ) → Prop :=
      fun X q U => ∀ x : Iic (-X),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
          (U x).2 (Iic (-X)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
          ((((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) + q x) * (U x).1)
          (Iic (-X)) (x : ℝ)
    let dOn : ∀ (D : C(T, ℝ)) (X : ℝ), κ ≤ X → C(Iic (-X), ℝ) :=
      fun D X hX => restrictScalar κ X hX D
    let recessive : ∀ (D : C(T, ℝ)) (X : ℝ), κ ≤ X →
        C(Iic (-X), ℝ × ℝ) → Prop :=
      fun D X hX U => ∃ A : ℝ,
        Tendsto (fun x : Iic (-X) => (U x).1 / dOn D X hX x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)
    let mass : ∀ (X : ℝ), C(Iic (-X), ℝ) → Iic (-X) → ℝ :=
      fun X q x => ∫ t : ℝ in Iic (x : ℝ),
        (Real.sqrt (1 + t ^ 2))⁻¹ *
          |q ⟨min t (-X), min_le_right t (-X)⟩|
    0 < κ ∧
    ∃ D : C(T, ℝ),
    (∀ F : C(T, ℝ),
      ((∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => F ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * F x) T (x : ℝ)) ∧
        Tendsto (fun x : T => F x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ↔
        F = D) ∧
    (∀ x : T, 0 < D x) ∧
    ((fun x : T => D x /
        (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
      =O[comap (fun x : T => (x : ℝ)) atBot]
        (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
    ((fun x : T =>
        deriv (fun t : ℝ => D
          ⟨min t (-κ), min_le_right t (-κ)⟩) (x : ℝ) /
          D x - (a / (x : ℝ) - (x : ℝ) / 2))
      =O[comap (fun x : T => (x : ℝ)) atBot]
        (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 3)) ∧
    ∃ Cν : ℝ, 0 < Cν ∧
    ∃ B : ℝ → ℝ → ℝ,
      (∀ c Cq : ℝ, 0 < c → 0 < Cq → 0 < B c Cq) ∧
      ∀ (X : ℝ) (hX : κ ≤ X) (q : C(Iic (-X), ℝ)),
        IntegrableOn (fun t : ℝ =>
          (Real.sqrt (1 + t ^ 2))⁻¹ *
            |q ⟨min t (-X), min_le_right t (-X)⟩|) (Iic (-X)) →
        ∃ Uminus : C(Iic (-X), ℝ × ℝ),
          solution X q Uminus ∧
          (∀ W : C(Iic (-X), ℝ × ℝ),
            (solution X q W ∧
              Tendsto (fun x : Iic (-X) => (W x).1 / dOn D X hX x)
                (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ↔
              W = Uminus) ∧
          (∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
            (recessive D X hX W ↔ ∃! A : ℝ, W = A • Uminus)) ∧
          (∀ x : Iic (-X),
            |(Uminus x).1 / dOn D X hX x - 1| ≤
              Cν * mass X q x * Real.exp (Cν * mass X q x)) ∧
          (∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
            recessive D X hX W → W ≠ 0 →
            ∃! p : ℝ × C(Iic (-X), ℝ),
              p.1 ≠ 0 ∧
              Tendsto p.2 (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 0) ∧
              (∀ x : Iic (-X),
                (W x).1 = p.1 * dOn D X hX x * (1 + p.2 x)) ∧
              (∀ x : Iic (-X), |p.2 x| ≤
                Cν * mass X q x * Real.exp (Cν * mass X q x))) ∧
          (∀ c Cq : ℝ, 0 < c → 0 < Cq →
            (∀ x : Iic (-X), |q x| ≤ Cq * Real.exp (-c * (x : ℝ) ^ 2)) →
            ∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
              recessive D X hX W → W ≠ 0 →
              ∃ A : ℝ, A ≠ 0 ∧
                Tendsto (fun x : Iic (-X) => (W x).1 / dOn D X hX x)
                  (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A) ∧
                (∀ᶠ x : Iic (-X) in comap (fun x : Iic (-X) => (x : ℝ)) atBot,
                  (W x).1 ≠ 0 ∧
                  |(W x).1 /
                      (A * Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1|
                    ≤ B c Cq / |(x : ℝ)| ^ 2 ∧
                  |(W x).2 / (W x).1 - (a / (x : ℝ) - (x : ℝ) / 2)|
                    ≤ B c Cq / |(x : ℝ)| ^ 3)) ∧
          ∃ (Y : ℝ) (hXY : X ≤ Y),
            (∀ x : Iic (-Y),
              0 < (restrictState X Y hXY Uminus x).1) ∧
            ∀ x0 : Iic (-Y), ∃ Uplus : C(Iic (-Y), ℝ × ℝ),
              solution Y (restrictScalar X Y hXY q) Uplus ∧
              (∀ x : Iic (-Y),
                (Uplus x).1 = (restrictState X Y hXY Uminus x).1 *
                  ∫ s : ℝ in (x0 : ℝ)..(x : ℝ),
                    ((Uminus ⟨min s (-X), min_le_right s (-X)⟩).1)⁻¹ ^ 2) ∧
              (∀ x : Iic (-Y),
                (restrictState X Y hXY Uminus x).1 * (Uplus x).2 -
                  (restrictState X Y hXY Uminus x).2 * (Uplus x).1 = 1) ∧
              (∀ W : C(Iic (-Y), ℝ × ℝ),
                solution Y (restrictScalar X Y hXY q) W →
                ∃! ab : ℝ × ℝ,
                  W = ab.1 • restrictState X Y hXY Uminus + ab.2 • Uplus) ∧
              (∀ c Cq : ℝ, 0 < c → 0 < Cq →
                (∀ x : Iic (-X), |q x| ≤ Cq * Real.exp (-c * (x : ℝ) ^ 2)) →
                ∀ᶠ x : Iic (-Y) in comap (fun x : Iic (-Y) => (x : ℝ)) atBot,
                  |(Uplus x).1 /
                    (-Real.rpow |(x : ℝ)| (-((ν : ℝ) + 1) / 2) *
                      Real.exp (((x : ℝ) ^ 2) / 4)) - 1| ≤
                    B c Cq / |(x : ℝ)| ^ 2) :=

by
  exact _root_.GiantVortex.weber_matching ν

end GiantVortex

end

section

open Filter
open scoped Topology

namespace GiantVortex

example :
    let leftData : Set.Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β Y => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧
        Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-Y), U.2 (-Y), deriv U.1 (-Y), deriv U.2 (-Y)]}
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J →
      ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ Y : ℝ, Y₀ ≤ Y →
          ∃ ell : J → (Fin 4 → ℝ),
            Continuous ell ∧
            ∀ β : J,
              ell β 0 = 1 ∧
              leftData β.val Y =
                (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) ∧
              Module.finrank ℝ
                (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ))) = 1 ∧
              |ell β 1| ≤ C * Real.exp (-c * Y ^ 2) ∧
              |ell β 2 -
                (Real.sqrt (β.val : ℝ) * Y -
                  (Real.sqrt (β.val : ℝ) - 1) / (2 * Y))| ≤ C / Y ^ 3 ∧
              |ell β 3| ≤ C * Real.exp (-c * Y ^ 2) :=

by
  exact _root_.GiantVortex.interface_left_line

end GiantVortex

end

section

namespace GiantVortex

example :
    ∀ (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ),
      ∃! T : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ),
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
          T (![U.1 s, U.2 s, deriv U.1 s, deriv U.2 s]) =
            ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t] :=

by exact _root_.GiantVortex.interface_transfer_existsUnique

end GiantVortex

end

section

namespace GiantVortex

example
    (β : Set.Ioo (0 : ℝ) 4) (t s : ℝ)
    (T : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) :
    (∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
      T (![U.1 s, U.2 s, deriv U.1 s, deriv U.2 s]) =
        ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t]) ↔
      T = interfaceTransfer β t s :=

by exact _root_.GiantVortex.interfaceTransfer_characterization β t s T

end GiantVortex

end

section

open Filter
open scoped Topology

namespace GiantVortex

example :
    let leftData : Set.Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β K => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧
        Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
    ∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact J → Set.OrdConnected J →
      (∀ β : J, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β.val U →
        (∃ A : ℝ,
          Tendsto (fun y : ℝ => U.1 y /
            (Real.rpow |y| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β.val : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) →
        (Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0)) →
        (Tendsto U.1 atTop (𝓝 0) ∧ Tendsto U.2 atTop (𝓝 0)) →
        U = (0, 0)) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ cR : ℝ, 0 < cR ∧ ∃ CR : ℝ, 0 < CR ∧
        ∃ H G : (β : J) →
          {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β.val U},
          let ZH : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(H β).val.1 y, (H β).val.2 y,
              deriv (H β).val.1 y, deriv (H β).val.2 y]
          let ZG : J → ℝ → (Fin 4 → ℝ) := fun β y =>
            ![(G β).val.1 y, (G β).val.2 y,
              deriv (G β).val.1 y, deriv (G β).val.2 y]
          (∀ β : J, ∀ Y : ℝ, K₀ ≤ Y →
            LinearIndependent ℝ (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ)) ∧
            interfaceRightData β.val Y =
              (Submodule.span ℝ
                (Set.range (![ZH β Y, ZG β Y] : Fin 2 → (Fin 4 → ℝ))) :
                  Set (Fin 4 → ℝ))) ∧
          (∀ Y : ℝ, K₀ ≤ Y →
            Continuous (fun β : J => ZH β Y) ∧
            Continuous (fun β : J => ZG β Y)) ∧
          (∀ β : J, ∀ y : ℝ, K₀ ≤ y →
            let a : ℝ := Real.sqrt (2 * (β.val : ℝ))
            let b : ℝ := Real.sqrt 2
            (‖ZH β y - Real.exp (-a * y) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ +
                ‖deriv (ZH β) y +
                  (a * Real.exp (-a * y)) • (![1, 0, -a, 0] : Fin 4 → ℝ)‖ ≤
              CR * Real.exp (-(a + cR) * y)) ∧
            (‖ZG β y - Real.exp (-b * y) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ +
                ‖deriv (ZG β) y +
                  (b * Real.exp (-b * y)) • (![0, 1, 0, -b] : Fin 4 → ℝ)‖ ≤
              CR * Real.exp (-(b + cR) * y))) ∧
          ∀ K : ℝ, K₀ ≤ K → ∃ ell : J → (Fin 4 → ℝ),
            Continuous ell ∧
            (∀ β : J, ell β 0 = 1 ∧ leftData β.val K =
              (Submodule.span ℝ ({ell β} : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))) ∧
            let M : J → ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) := fun β t =>
              (ContinuousLinearMap.proj (0 : Fin 3)).smulRight
                  (interfaceTransfer β.val t (-K) (ell β)) -
                (ContinuousLinearMap.proj (1 : Fin 3)).smulRight (ZH β t) -
                (ContinuousLinearMap.proj (2 : Fin 3)).smulRight (ZG β t)
            (∀ β : J, Module.finrank ℝ (LinearMap.range (M β K).toLinearMap) = 3) ∧
            (∃ c : ℝ, 0 < c ∧ ∀ (β : J) (z : Fin 3 → ℝ),
              c * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 3))‖ ≤
                ‖(WithLp.toLp 2 (M β K z) : EuclideanSpace ℝ (Fin 4))‖) ∧
            ∀ (t : ℝ) (β : J),
              Module.finrank ℝ (LinearMap.range (M β t).toLinearMap) = 3 :=

by exact _root_.GiantVortex.interface_matching

end GiantVortex

end

section
open MeasureTheory Set
namespace GiantVortex

example
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a < b) (u : IntervalH2 F a b) (i : Fin 2) :
    ∃! v : C(Icc a b, F),
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ ht : t ∈ Icc a b, u.val i.castSucc t = v ⟨t, ht⟩ :=

by exact _root_.GiantVortex.intervalH2_existsUnique_representative hab u i

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
    let leftData : Ioo (0 : ℝ) 4 → ℝ → Set (Fin 4 → ℝ) :=
      fun β K => {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
        InterfaceJacobiSolution β U ∧
        (∃ A : ℝ, Tendsto (fun y : ℝ => U.1 y /
          (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
        Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
        z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J →
      ∃ K₀ : ℝ, ∃ hK₀ : 0 < K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K,
        ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J, ∀ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-K) K,
          let hab : -K < K := (neg_lt_zero.mpr (hK₀.trans_le hK)).trans (hK₀.trans_le hK)
          let v : Fin 2 → C(Icc (-K) K, EuclideanSpace ℝ (Fin 2)) := fun i =>
            (intervalH2_existsUnique_representative hab V i).exists.choose
          let Cminus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
            v 0 ⟨-K, le_rfl, hab.le⟩ 0, v 0 ⟨-K, le_rfl, hab.le⟩ 1,
            v 1 ⟨-K, le_rfl, hab.le⟩ 0, v 1 ⟨-K, le_rfl, hab.le⟩ 1]
          let Cplus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
            v 0 ⟨K, hab.le, le_rfl⟩ 0, v 0 ⟨K, hab.le, le_rfl⟩ 1,
            v 1 ⟨K, hab.le, le_rfl⟩ 0, v 1 ⟨K, hab.le, le_rfl⟩ 1]
          ‖V.val‖ ≤ C * (
            Real.sqrt (∫ y in Icc (-K) K,
              ‖V.val 2 y - interfaceJacobiPotential β y (V.val 0 y)‖ ^ 2) +
            Metric.infDist Cminus ((WithLp.toLp 2) '' leftData β K) +
            Metric.infDist Cplus ((WithLp.toLp 2) '' interfaceRightData β K)) :=

by exact _root_.GiantVortex.interface_finite_window_estimate

end GiantVortex
end

section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex

example {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) :=

by exact _root_.GiantVortex.radialMagneticRadius_existsUnique hn hβ hU hmin

end GiantVortex
end

section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex

example {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (S : ℝ) :
    (0 < S ∧ (fun r => U.2 r - (1 - r ^ 2 / S ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4)) ↔ S = radialMagneticRadius hn hβ hU hmin :=

by exact _root_.GiantVortex.radialMagneticRadius_characterization hn hβ hU hmin S

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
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

by exact _root_.GiantVortex.boundary_residual

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∃ D : Ioi (0 : ℝ) → ℝ, (∀ A, 0 < D A) ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        (∀ η ∈ Icc L₀ (R ^ (α : ℝ)),
          U.1 (R - η) ≤ C * Real.exp (-c * η ^ 2)) ∧
        (∀ A : Ioi (0 : ℝ),
          U.1 (R - R ^ (α : ℝ)) ≤ D A * R ^ (-(A : ℝ))) :=

by exact _root_.GiantVortex.core_gaussian_barrier

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let R₀ := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
        |R / R₀ - 1| < ε ∧ |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| < ε :=

by exact _root_.GiantVortex.coarse_radius_localization

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
        let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        let b : ℝ := 2 * (n : ℝ) / R ^ 2
        ∀ η ∈ Icc L₀ (R ^ (α : ℝ)),
          Φ η + |deriv Φ η| / (1 + η) ≤ C * Real.exp (-c * η ^ 2) ∧
          0 ≤ q (R - η) ∧
          q (R - η) ≤ C * Real.exp (-c * η ^ 2) / (R * (1 + η)) ∧
          |deriv q (R - η)| ≤ C * Real.exp (-c * η ^ 2) / R ∧
          |Γ η - b * η| ≤ C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η)) ∧
          |deriv Γ η - b| ≤ C * (η / R + Real.exp (-c * η ^ 2)) ∧
          |deriv (deriv Γ) η| ≤
            C * (1 / R + η / R ^ 2 + (1 + η) * Real.exp (-c * η ^ 2)) :=

by exact _root_.GiantVortex.core_clearing_out

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        let b : ℝ := 2 * (n : ℝ) / R ^ 2
        |U.2 (R - L) - (1 - (R - L) ^ 2 / R ^ 2)| ≤
          C * Real.exp (-c * L ^ 2) / (R * (1 + L)) ∧
        |-(deriv U.2 (R - L)) - 2 * (R - L) / R ^ 2| ≤
          C * Real.exp (-c * L ^ 2) / R ∧
        |Γ (-L) - b * L| ≤ C * (L ^ 2 / R + Real.exp (-c * L ^ 2) / (1 + L)) ∧
        |deriv Γ (-L) + b| ≤ C * (L / R + Real.exp (-c * L ^ 2)) :=

by exact _root_.GiantVortex.fixed_window_magnetic

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        U.1 0 = 0 → U.2 0 = 1 →
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        ∀ M ∈ Icc L₀ (R ^ (α : ℝ)),
          sSup (U.1 '' Icc 0 (R - M)) +
              sSup ((fun r => |derivWithin U.1 (Ici 0) r| / (1 + R - r)) '' Icc 0 (R - M)) ≤
            C * Real.exp (-c * M ^ 2) ∧
          sSup ((fun r => |q r|) '' Icc 0 (R - M)) +
              R * sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 (R - M)) ≤
            C * Real.exp (-c * M ^ 2) :=

by
  exact _root_.GiantVortex.fixed_core_clearing_out

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ β : Ioi (0 : ℝ), ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j),
      Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) β (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) β V → radialEnergy (n j) β (U j) ≤ radialEnergy (n j) β V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) β.property (hU j) (hmin j)
      let Φn : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γn : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ Φ Γ : ℝ → ℝ, ContDiff ℝ 2 Φ → ContDiff ℝ 2 Γ →
      (∀ M : ℝ, 0 ≤ M → ∀ k : ℕ, k ≤ 2 →
        TendstoUniformlyOn (fun j => iteratedDeriv k (Φn j)) (iteratedDeriv k Φ) atTop (Icc (-M) M) ∧
        TendstoUniformlyOn (fun j => iteratedDeriv k (Γn j)) (iteratedDeriv k Γ) atTop (Icc (-M) M)) →
      (∀ y, deriv (deriv Φ) y = Γ y ^ 2 * Φ y + (β : ℝ) * Φ y * (Φ y ^ 2 - 1)) →
      (∀ y, deriv (deriv Γ) y = 2 * Γ y * Φ y ^ 2) →
      Tendsto Φ atBot (𝓝 0) →
      Tendsto (fun y => Γ y + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) →
      (∀ y, 0 ≤ Φ y ∧ Φ y ≤ 1 ∧ 0 ≤ deriv Φ y ∧ 0 ≤ Γ y ∧ deriv Γ y ≤ 0) ∧
      Tendsto Φ atTop (𝓝 1) ∧ Tendsto Γ atTop (𝓝 0) :=

by
  exact _root_.GiantVortex.right_endpoint_compact

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
    (∀ β : Ioo (0 : ℝ) 4, ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j),
      Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) β (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) β V → radialEnergy (n j) β (U j) ≤ radialEnergy (n j) β V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) β.property.1 (hU j) (hmin j)
      let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ y ∈ Icc (-M) M,
          |Φ j y - (interfaceOrbit β).1 y| + |Γ j y - (interfaceOrbit β).2 y| +
            |deriv (Φ j) y - deriv (interfaceOrbit β).1 y| +
            |deriv (Γ j) y - deriv (interfaceOrbit β).2 y| < ε) ∧
    (∀ K : Set (Ioo (0 : ℝ) 4), IsCompact K →
      ∀ β : ℕ → Ioo (0 : ℝ) 4, (∀ j, β j ∈ K) →
      ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) (β j) (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) (β j) V →
        radialEnergy (n j) (β j) (U j) ≤ radialEnergy (n j) (β j) V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (β j).property.1 (hU j) (hmin j)
      let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ y ∈ Icc (-M) M,
          |Φ j y - (interfaceOrbit (β j)).1 y| + |Γ j y - (interfaceOrbit (β j)).2 y| +
            |deriv (Φ j) y - deriv (interfaceOrbit (β j)).1 y| +
            |deriv (Γ j) y - deriv (interfaceOrbit (β j)).2 y| < ε) :=

by
  exact _root_.GiantVortex.qualitative_boundary_convergence

end GiantVortex
end

section
open Set MeasureTheory
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let I := Icc L T
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let p : ℝ → ℝ := fun η =>
            Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
          let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
          let G : ℝ → ℝ := fun η =>
            (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
          L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
            ∃ d g e_d e_g : ℝ → ℝ,
              ContDiffOn ℝ 2 d I ∧ ContDiffOn ℝ 2 g I ∧
              ContDiffOn ℝ 1 e_d I ∧ ContDiffOn ℝ 1 e_g I ∧
              (∀ η ∈ I,
                derivWithin (derivWithin d I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * d η ∧
                derivWithin (derivWithin g I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * g η ∧
                d η * derivWithin g I η - derivWithin d I η * g η = 1 ∧
                0 < d η ∧ 0 < g η ∧
                d η = D η * (1 + e_d η) ∧
                g η = G η * (1 + e_g η) ∧
                |e_d η| + |e_g η| +
                    |derivWithin e_d I η| / p η + |derivWithin e_g I η| / p η +
                    |derivWithin d I η / (p η * D η) + 1| +
                    |derivWithin g I η / (p η * G η) - 1| ≤ C / L ^ 2) ∧
              d T = D T ∧ derivWithin d I T = derivWithin D I T ∧
              derivWithin g I L * G L = g L * derivWithin G I L ∧
              (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F I →
                (∀ η ∈ I, derivWithin (derivWithin F I) I η =
                  (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * F η) →
                ∃! A : ℝ × ℝ, ∀ η ∈ I, F η = A.1 * d η + A.2 * g η) :=

by
  exact _root_.GiantVortex.finite_weber_frame

end GiantVortex
end

section
open Set MeasureTheory
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let I := Icc L T
          let b : ℝ := 2 * (n : ℝ) / R ^ 2
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let p : ℝ → ℝ := fun η =>
            Real.sqrt ((Γ η) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          L < T ∧ T < R ∧ (∀ η ∈ I, 0 < p η) ∧
          (∀ η ∈ I,
            |p η - (b * η - (β : ℝ) / (2 * b * η))| ≤
              C * (1 / η ^ 3 + η ^ 2 / R) ∧
            |derivWithin p I η - (b + (β : ℝ) / (2 * b * η ^ 2))| ≤
              C * (1 / η ^ 4 + η / R) ∧
            |derivWithin (derivWithin p I) I η + (β : ℝ) / (b * η ^ 3)| ≤
              C * (1 / η ^ 5 + 1 / R)) ∧
          (∫ η in L..T,
            |derivWithin (derivWithin p I) I η| / (p η) ^ 2 +
              |derivWithin p I η| ^ 2 / (p η) ^ 3 +
              (β : ℝ) * (Φ η) ^ 2 / p η) ≤ C / L ^ 2 :=

by
  exact _root_.GiantVortex.true_overlap_estimates

end GiantVortex
end

section
open Set MeasureTheory
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L → ∃ C_L : ℝ, 0 < C_L ∧
      ∀ α αhat : Ioo (0 : ℝ) 1, (α : ℝ) < (αhat : ℝ) →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
          ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
          ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
            radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let M : J → Ici N → ℝ := fun β n => R β n ^ (α : ℝ)
          let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
          let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
          let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
          let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
            (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
          let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
          let p : J → Ici N → ℝ → ℝ := fun β n η =>
            Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
          let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
          let D : J → Ici N → ℝ → ℝ := fun β n η =>
            (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
          let G : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
          ∀ d g : J → Ici N → ℝ → ℝ,
          (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧ ContDiffOn ℝ 2 (g β n) (I β n)) →
          (∀ (β : J) (n : Ici N) η, η ∈ I β n →
            derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
            derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
          (∀ (β : J) (n : Ici N),
            d β n (T β n) = D β n (T β n) ∧
            derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
            derivWithin (g β n) (I β n) L * G β n L =
                g β n L * derivWithin (G β n) (I β n) L ∧
            d β n L * derivWithin (g β n) (I β n) L -
                derivWithin (d β n) (I β n) L * g β n L = 1) →
          let A : J → Ici N → ℝ := fun β n =>
            Ψ β n L * derivWithin (g β n) (I β n) L -
              derivWithin (Ψ β n) (I β n) L * g β n L
          let B : J → Ici N → ℝ := fun β n =>
            d β n L * derivWithin (Ψ β n) (I β n) L -
              derivWithin (d β n) (I β n) L * Ψ β n L
          (∀ (β : J) (n : Ici N),
            L < M β n ∧ M β n < T β n ∧ T β n < R β n ∧
            (∀ η ∈ I β n,
              0 < p β n η ∧ 0 < d β n η ∧ 0 < g β n η ∧
              Ψ β n η = A β n * d β n η + B β n * g β n η) ∧
            |B β n| * g β n L ≤ C * Real.exp (-S β n (T β n)) * Real.exp (-c * T β n ^ 2)) ∧
          (∀ A_lim : J → ℝ,
            (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
              |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| < ε) →
            (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ |A_lim β|) →
            ∃ N₂ : ℕ, ∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
              sSup ((fun η => |B β n| * g β n η / (|A β n| * d β n η)) '' Icc L (M β n)) ≤
                C_L * Real.exp (-c * T β n ^ 2 + C * M β n ^ 2)) :=

by
  exact _root_.GiantVortex.recessive_selection

end GiantVortex
end

section
open Set MeasureTheory
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L →
      ∀ α αhat : Ioo (0 : ℝ) (1 / 3), (α : ℝ) < (αhat : ℝ) →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
          ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
          ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
            radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let M : J → Ici N → ℝ := fun β n => R β n ^ (α : ℝ)
          let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
          let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
          let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
          let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
            (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
          let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
          let p : J → Ici N → ℝ → ℝ := fun β n η =>
            Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
          let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
          let D : J → Ici N → ℝ → ℝ := fun β n η =>
            (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
          let G : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
          ∀ d g : J → Ici N → ℝ → ℝ,
          (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧ ContDiffOn ℝ 2 (g β n) (I β n)) →
          (∀ (β : J) (n : Ici N) η, η ∈ I β n →
            derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
            derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
          (∀ (β : J) (n : Ici N),
            d β n (T β n) = D β n (T β n) ∧
            derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
            derivWithin (g β n) (I β n) L * G β n L =
                g β n L * derivWithin (G β n) (I β n) L ∧
            d β n L * derivWithin (g β n) (I β n) L -
                derivWithin (d β n) (I β n) L * g β n L = 1) →
          let A : J → Ici N → ℝ := fun β n =>
            Ψ β n L * derivWithin (g β n) (I β n) L -
              derivWithin (Ψ β n) (I β n) L * g β n L
          let b : J → Ici N → ℝ := fun β n => 2 * (n : ℕ) / R β n ^ 2
          let coefficient : J → Ici N → ℝ := fun β n =>
            (Real.sqrt (R β n))⁻¹ * A β n * (Real.sqrt (b β n))⁻¹ *
              Real.exp (b β n * L ^ 2 / 2) * L ^ (-(β.1 : ℝ) / (2 * b β n))
          ∀ A_lim : J → ℝ,
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| < ε) →
          (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ |A_lim β|) →
          ∃ r : J → Ici N → ℝ → ℝ, ∃ N₂ : ℕ,
            (∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
              L < M β n ∧ M β n < T β n ∧ T β n < R β n ∧
              ContDiffOn ℝ 1 (r β n) (Icc (-M β n) (-L)) ∧
              ∀ y ∈ Icc (-M β n) (-L),
                (U β n).1 (R β n + y) =
                  coefficient β n * |y| ^ (((β.1 : ℝ) / b β n - 1) / 2) *
                    Real.exp (-b β n * y ^ 2 / 2) * (1 + r β n y)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N₃ : ℕ, ∀ (β : J) (n : Ici N),
              max N₂ N₃ ≤ (n : ℕ) → ∀ y ∈ Icc (-M β n) (-L),
                |r β n y| + |derivWithin (r β n) (Icc (-M β n) (-L)) y| / p β n (-y) ≤
                  C / L ^ 2 + ε) :=

by
  exact _root_.GiantVortex.core_weber_asymptotics

end GiantVortex
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto
        (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
          (η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      (∀ (β : J) (η : ℝ), L₀ ≤ η →
        |(interfaceOrbit β.1).1 (-η) /
            (Ctail β * η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2)) - 1| ≤ C / η ^ 2 ∧
        |(-deriv (interfaceOrbit β.1).1 (-η)) / (interfaceOrbit β.1).1 (-η) -
          ((Real.sqrt (β.1 : ℝ) - 1) / (2 * η) - Real.sqrt (β.1 : ℝ) * η)| ≤
            C / η ^ 3) ∧
      ∀ L : ℝ, L₀ ≤ L →
      let p_lim : J → ℝ → ℝ := fun β η =>
        Real.sqrt ((interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ))
      let Q_lim : J → ℝ → ℝ := fun β η =>
        (interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ) +
          (β.1 : ℝ) * (interfaceOrbit β.1).1 (-η) ^ 2
      let D_lim : J → ℝ → ℝ := fun β η =>
        (Real.sqrt (p_lim β η))⁻¹ * Real.exp (-(∫ s in L..η, p_lim β s))
      ∃ d_lim : J → ℝ → ℝ,
        (∀ β : J,
          ContDiffOn ℝ 2 (d_lim β) (Ici L) ∧
          (∀ η ∈ Ici L,
            0 < p_lim β η ∧ 0 < d_lim β η ∧
            derivWithin (derivWithin (d_lim β) (Ici L)) (Ici L) η =
              Q_lim β η * d_lim β η) ∧
          Tendsto (fun η => d_lim β η / D_lim β η) atTop (𝓝 (1 : ℝ)) ∧
          (∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ici L) →
            (∀ η ∈ Ici L, derivWithin (derivWithin f (Ici L)) (Ici L) η =
              Q_lim β η * f η) →
            Tendsto (fun η => f η / D_lim β η) atTop (𝓝 (1 : ℝ)) →
            EqOn f (d_lim β) (Ici L))) ∧
        Continuous (fun β : J => d_lim β L) ∧
        Continuous (fun β : J => derivWithin (d_lim β) (Ici L) L) ∧
        let A_lim : J → ℝ := fun β => (interfaceOrbit β.1).1 (-L) / d_lim β L
        Continuous A_lim ∧
        (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ A_lim β) ∧
        (∀ (β : J) η, η ∈ Ici L →
          (interfaceOrbit β.1).1 (-η) = A_lim β * d_lim β η) ∧
        ∀ αhat : Ioo (0 : ℝ) 1,
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
        ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
        ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
          radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
        let R : J → Ici N → ℝ := fun β n =>
          radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
        let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
        let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
        let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
        let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
          (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
        let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
        let p : J → Ici N → ℝ → ℝ := fun β n η =>
          Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
        let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
        let D : J → Ici N → ℝ → ℝ := fun β n η =>
          (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
        let G : J → Ici N → ℝ → ℝ := fun β n η =>
          (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
        ∀ d g : J → Ici N → ℝ → ℝ,
        (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧
          ContDiffOn ℝ 2 (g β n) (I β n)) →
        (∀ (β : J) (n : Ici N) η, η ∈ I β n →
          derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
              (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
          derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
              (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
        (∀ (β : J) (n : Ici N),
          d β n (T β n) = D β n (T β n) ∧
          derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
          derivWithin (g β n) (I β n) L * G β n L =
              g β n L * derivWithin (G β n) (I β n) L ∧
          d β n L * derivWithin (g β n) (I β n) L -
              derivWithin (d β n) (I β n) L * g β n L = 1) →
        let A : J → Ici N → ℝ := fun β n =>
          Ψ β n L * derivWithin (g β n) (I β n) L -
            derivWithin (Ψ β n) (I β n) L * g β n L
        let B : J → Ici N → ℝ := fun β n =>
          d β n L * derivWithin (Ψ β n) (I β n) L -
            derivWithin (d β n) (I β n) L * Ψ β n L
        (∀ (β : J) (n : Ici N), L < T β n ∧ T β n < R β n ∧
          ∀ η ∈ I β n, Ψ β n η = A β n * d β n η + B β n * g β n η) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
          |d β n L - d_lim β L| +
          |derivWithin (d β n) (I β n) L - derivWithin (d_lim β) (Ici L) L| +
          |(Real.sqrt (R β n))⁻¹ * A β n * d β n L - A_lim β * d_lim β L| +
          |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| +
          (Real.sqrt (R β n))⁻¹ * |B β n| *
            (|g β n L| + |derivWithin (g β n) (I β n) L|) +
          |(Real.sqrt (R β n))⁻¹ * Ψ β n L - (interfaceOrbit β.1).1 (-L)| +
          |(Real.sqrt (R β n))⁻¹ * derivWithin (Ψ β n) (I β n) L +
            deriv (interfaceOrbit β.1).1 (-L)| < ε) :=

by
  exact _root_.GiantVortex.left_weber_projection

end GiantVortex
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      (∀ (β : J) (n : ℕ) (hn : 2 ≤ n)
          (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n (β.1 : ℝ) U)
          (hmin : ∀ V, RadialAdmissible n (β.1 : ℝ) V →
            radialEnergy n (β.1 : ℝ) U ≤ radialEnergy n (β.1 : ℝ) V),
        let R := radialMagneticRadius hn β.1.property.1 hU hmin
        let F₀ : ℝ → ℝ := fun η => if η < R then U.1 (R - η) else 0
        let F₁ : ℝ → ℝ := fun η => if η < R then -deriv U.1 (R - η) else 0
        let F₂ : ℝ → ℝ := fun η => if η < R then deriv (deriv U.1) (R - η) else 0
        ∀ M : ℝ, 0 < M → ∃ z : IntervalH2 ℝ 0 M,
          z.val 0 =ᵐ[volume.restrict (Icc 0 M)] F₀ ∧
          z.val 1 =ᵐ[volume.restrict (Icc 0 M)] F₁ ∧
          z.val 2 =ᵐ[volume.restrict (Icc 0 M)] F₂) ∧
      ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto
        (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
          (η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L →
        (∀ (N : ℕ) (hN : 2 ≤ N)
            (U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ))
            (hU : ∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n))
            (hmin : ∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
              radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let F : J → Ici N → ℝ → ℝ := fun β n η =>
            if η < R β n then (U β n).1 (R β n - η) else 0
          let F₂ : J → Ici N → ℝ → ℝ := fun β n η =>
            if η < R β n then deriv (deriv (U β n).1) (R β n - η) else 0
          let V : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 + η ^ 2) * (F β n η - (interfaceOrbit β.1).1 (-η))
          let V₂ : J → Ici N → ℝ → ℝ := fun β n η =>
            F₂ β n η - deriv (deriv (interfaceOrbit β.1).1) (-η)
          (∀ (β : J) (n : Ici N),
            MemLp (V β n) 2 (volume.restrict (Ioi L)) ∧
            MemLp (V₂ β n) 2 (volume.restrict (Ioi L))) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            (eLpNorm (V β n) 2 (volume.restrict (Ioi L))).toReal +
              (eLpNorm (V₂ β n) 2 (volume.restrict (Ioi L))).toReal < ε)) ∧
        (∀ αhat : Ioo (0 : ℝ) (1 / 3),
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
          ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
          ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
            radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
          let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
          let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
          let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
            (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
          let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
          let p : J → Ici N → ℝ → ℝ := fun β n η =>
            Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
          let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
          let D : J → Ici N → ℝ → ℝ := fun β n η =>
            (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
          let G : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
          ∀ d g : J → Ici N → ℝ → ℝ,
          (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧
            ContDiffOn ℝ 2 (g β n) (I β n)) →
          (∀ (β : J) (n : Ici N) η, η ∈ I β n →
            derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
            derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
          (∀ (β : J) (n : Ici N),
            d β n (T β n) = D β n (T β n) ∧
            derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
            derivWithin (g β n) (I β n) L * G β n L =
                g β n L * derivWithin (G β n) (I β n) L ∧
            d β n L * derivWithin (g β n) (I β n) L -
                derivWithin (d β n) (I β n) L * g β n L = 1) →
          let A : J → Ici N → ℝ := fun β n =>
            Ψ β n L * derivWithin (g β n) (I β n) L -
              derivWithin (Ψ β n) (I β n) L * g β n L
          let b : J → Ici N → ℝ := fun β n => 2 * (n : ℕ) / R β n ^ 2
          let coefficient : J → Ici N → ℝ := fun β n =>
            (Real.sqrt (R β n))⁻¹ * A β n * (Real.sqrt (b β n))⁻¹ *
              Real.exp (b β n * L ^ 2 / 2) * L ^ (-(β.1 : ℝ) / (2 * b β n))
          (∀ (β : J) (n : Ici N), L < T β n ∧ T β n < R β n) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            |coefficient β n / Ctail β - 1| ≤ C / L ^ 2 + ε)) :=

by
  exact _root_.GiantVortex.left_coefficient_matching

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          ∃ hKR : K < R,
            ∃! D : C(Ico K R, ℝ),
              D ⟨K, le_rfl, hKR⟩ = 1 ∧
              (∃ E : C(Ico K R, ℝ), ∃ F G : ℝ → ℝ,
                (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                (∀ x : Ico K R,
                  HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                  HasDerivWithinAt G
                    ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                      (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                    (Ico K R) (x : ℝ))) ∧
              (∃ c : ℝ, 0 < c ∧
                Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 c)) :=

by
  exact _root_.GiantVortex.regular_origin_well_defined

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
            ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
              let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
              ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                D ⟨K, le_rfl, hKR⟩ = 1 ∧
                (∃ F G : ℝ → ℝ,
                  (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                  (∀ x : Ico K R,
                    HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                    HasDerivWithinAt G
                      ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
                        1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ))) ∧
                (∃ a : ℝ, 0 < a ∧
                  Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                    (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                (∀ x : Ico K R,
                  let π := Real.sqrt (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                    (β : ℝ) - 1 / (4 * (R - x) ^ 2))
                  0 < D x ∧ c * (1 + (x : ℝ)) ≤ -E x / D x ∧
                    |(-E x / D x) - π| ≤ C * π / (1 + (x : ℝ))) ∧
                (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
                  D y / D x ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) :=

by
  exact _root_.GiantVortex.regular_origin_riccati_bounds

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
          ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
              ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V →
                radialEnergy n β U ≤ radialEnergy n β V),
                let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let Λ := Clog * Real.sqrt (Real.log R)
                let V₀ : ℝ → ℝ := fun η =>
                  ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 - (β : ℝ) -
                    1 / (4 * (R - η) ^ 2)
                K < Λ ∧ 2 * Λ < R - 1 ∧
                  ∀ η ∈ Icc K (2 * Λ),
                    c * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ C * (1 + η) ^ 2 ∧
                    |deriv V₀ η| ≤ C * (1 + η) ∧ |deriv (deriv V₀) η| ≤ C :=

by
  exact _root_.GiantVortex.regular_origin_window_coefficients

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let R₀ := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
        |R - R₀| ≤ C ∧ |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| ≤ C / R :=

by
  exact _root_.GiantVortex.preliminary_radius_localization

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
          ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
                ∃ d e : C(Ici K, ℝ),
                  d ⟨K, le_rfl⟩ = 1 ∧
                  (∀ x : Ici K, 0 < d x) ∧
                  Tendsto d (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                  (∃ f g : ℝ → ℝ,
                    (∀ x : Ici K, f x = d x ∧ g x = e x) ∧
                    (∀ x : Ici K,
                      HasDerivWithinAt f (e x) (Ici K) (x : ℝ) ∧
                      HasDerivWithinAt g (((β : ℝ) * (x : ℝ) ^ 2 - β) * d x)
                        (Ici K) (x : ℝ))) ∧
                  ∀ n : ℕ, ∀ hn : N ≤ n,
                    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                      let Λ := Clog * Real.sqrt (Real.log R)
                      let V₀ : ℝ → ℝ := fun η =>
                        ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 - (β : ℝ) -
                          1 / (4 * (R - η) ^ 2)
                      K < Λ ∧ 2 * Λ < R - 1 ∧
                      ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                        D ⟨K, le_rfl, hKR⟩ = 1 ∧
                        (∃ F G : ℝ → ℝ,
                          (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                          (∀ x : Ico K R,
                            HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                            HasDerivWithinAt G (V₀ x * D x) (Ico K R) (x : ℝ))) ∧
                        (∃ a : ℝ, 0 < a ∧
                          Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                        (∀ x : Ico K R,
                          0 < D x ∧ c * (1 + (x : ℝ)) ≤ -E x / D x ∧
                            |-E x / D x - Real.sqrt (V₀ x)| ≤
                              C * Real.sqrt (V₀ x) / (1 + (x : ℝ))) ∧
                        (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
                          D y / D x ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) ∧
                        (∀ η ∈ Icc K (2 * Λ),
                          c * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ C * (1 + η) ^ 2 ∧
                          |deriv V₀ η| ≤ C * (1 + η) ∧ |deriv (deriv V₀) η| ≤ C ∧
                          |V₀ η - ((β : ℝ) * η ^ 2 - β)| +
                            (1 + η)⁻¹ * |deriv (fun t => V₀ t - ((β : ℝ) * t ^ 2 - β)) η| ≤
                              C * (1 + η) ^ 3 / R) ∧
                        (∀ x : Ico K R, (x : ℝ) ≤ 2 * Λ →
                          |-E x / D x - -e ⟨x, x.property.1⟩ / d ⟨x, x.property.1⟩| ≤
                            C * (1 + (x : ℝ)) ^ 2 / R +
                              C * (1 + 2 * Λ) ^ C * Real.exp (-c * ((2 * Λ) ^ 2 - (x : ℝ) ^ 2))) ∧
                        (∀ x : Ico K R, (x : ℝ) ≤ Λ →
                          |D x - d ⟨x, x.property.1⟩| +
                            (1 + (x : ℝ))⁻¹ * |E x - e ⟨x, x.property.1⟩| ≤
                              C / R * (1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2))) :=

by
  exact _root_.GiantVortex.regular_origin_comparison

end GiantVortex
end

section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p₀ : ℝ, 0 ≤ p₀ →
        ∃ c : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β : ℝ) / 2) ∧
          ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
            ∃ pStar : ℝ, p₀ + 2 ≤ pStar ∧
              ∃ Cbasic Csame₀ CsameStar : ℝ,
                0 < Cbasic ∧ 0 < Csame₀ ∧ 0 < CsameStar ∧
                ∀ K : ℝ, ∀ hK : K₀ ≤ K, ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
                    ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
                      ∃ B Mlim : ∀ T : ℝ, K < T →
                        C(Icc K T, ℝ) →ₗ[ℝ] IntervalC1.Jet K T,
                        (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ),
                          ∃ v vp : ℝ → ℝ,
                            ContinuousOn v (Ici K) ∧ ContinuousOn vp (Ici K) ∧
                            (∀ x : Icc K T,
                              v x = IntervalC1.value (B T hKT F) x ∧
                              vp x = IntervalC1.velocity (B T hKT F) x) ∧
                            (∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x) ∧
                            (∀ x ∈ Ico K T, HasDerivWithinAt vp
                              (((β : ℝ) * x ^ 2 - β) * v x + IccExtend hKT.le F x)
                              (Ico K T) x) ∧
                            (∀ x ∈ Ioi T, HasDerivWithinAt vp
                              (((β : ℝ) * x ^ 2 - β) * v x) (Ioi T) x) ∧
                            v K = 0 ∧ Tendsto v atTop (𝓝 0) ∧
                            (∀ u up : ℝ → ℝ,
                              ContinuousOn u (Ici K) → ContinuousOn up (Ici K) →
                              (∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x) →
                              (∀ x ∈ Ico K T, HasDerivWithinAt up
                                (((β : ℝ) * x ^ 2 - β) * u x + IccExtend hKT.le F x)
                                (Ico K T) x) →
                              (∀ x ∈ Ioi T, HasDerivWithinAt up
                                (((β : ℝ) * x ^ 2 - β) * u x) (Ioi T) x) →
                              u K = 0 → Tendsto u atTop (𝓝 0) →
                              ∀ x ∈ Ici K, u x = v x ∧ up x = vp x)) ∧
                        (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ),
                          ∀ x : Icc K T,
                            IntervalC1.value (Mlim T hKT F) x =
                              ∫ s in (x : ℝ)..T, (s - x) * IccExtend hKT.le F s) ∧
                        (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ),
                          ∀ x : Icc K T,
                            IntervalC1.value (Mlim T hKT F) x =
                              ∫ s in Ici (x : ℝ), (s - x) *
                                (if s ≤ T then IccExtend hKT.le F s else 0)) ∧
                        ∀ n : ℕ, ∀ hn : N ≤ n,
                          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                          ∀ hmin : (∀ V, RadialAdmissible n β V →
                            radialEnergy n β U ≤ radialEnergy n β V),
                            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                            let Λ := Clog * Real.sqrt (Real.log R)
                            let V₀ : ℝ → ℝ := fun η =>
                              ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 -
                                (β : ℝ) - 1 / (4 * (R - η) ^ 2)
                            K < Λ ∧ 2 * Λ < R - 1 ∧
                            ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                              D ⟨K, le_rfl, hKR⟩ = 1 ∧
                              (∀ x : Ico K R, 0 < D x) ∧
                              (∃ a : ℝ, 0 < a ∧
                                Tendsto (fun x : Ico K R =>
                                  D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                              ∃ d dp : ℝ → ℝ,
                                (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                                (∀ x : Ico K R,
                                  HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                  HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                                let ell : ℝ → ℝ := fun η => d η * ∫ s in K..η, (d s ^ 2)⁻¹
                                let ellp : ℝ → ℝ := fun η =>
                                  dp η * (∫ s in K..η, (d s ^ 2)⁻¹) + (d η)⁻¹
                                ell K = 0 ∧ ellp K = 1 ∧
                                (∀ x : Ico K R,
                                  HasDerivWithinAt ell (ellp x) (Ico K R) (x : ℝ) ∧
                                  HasDerivWithinAt ellp (V₀ x * ell x) (Ico K R) (x : ℝ)) ∧
                                (∀ x : Ico K R, ell x * dp x - ellp x * d x = -1) ∧
                                ∀ T : ℝ, ∀ hKT : K < T, T ≤ Λ →
                                  ∃ S Shat M : C(Icc K T, ℝ) →ₗ[ℝ] IntervalC1.Jet K T,
                                    let G : Icc K T → Icc K T → ℝ := fun x s =>
                                      if (x : ℝ) ≤ s then -ell x * d s else -d x * ell s
                                    let ha : -1 < K := by linarith only [hK₀, hK]
                                    let X := IntervalGaussian.jetNorm (b := T) ha c
                                    let Y := IntervalGaussian.sourceNorm (b := T) ha c
                                    (∀ x s : Icc K T,
                                      |G x s| ≤ Cbasic / (1 + min (x : ℝ) (s : ℝ)) *
                                        Real.exp (-2 * c * |(x : ℝ) ^ 2 - (s : ℝ) ^ 2|)) ∧
                                    (∀ x s : Icc K T, (x : ℝ) ≤ s →
                                      |-ellp x * d s| / (1 + (x : ℝ)) ≤
                                        Cbasic / (1 + min (x : ℝ) (s : ℝ)) *
                                          Real.exp (-2 * c * |(x : ℝ) ^ 2 - (s : ℝ) ^ 2|)) ∧
                                    (∀ x s : Icc K T, (s : ℝ) ≤ x →
                                      |-dp x * ell s| / (1 + (x : ℝ)) ≤
                                        Cbasic / (1 + min (x : ℝ) (s : ℝ)) *
                                          Real.exp (-2 * c * |(x : ℝ) ^ 2 - (s : ℝ) ^ 2|)) ∧
                                    (∀ s : Icc K T,
                                      -dp s * ell s - (-ellp s * d s) = 1) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      (∀ x : Icc K T, IntervalC1.value (S F) x =
                                        ∫ s in K..T,
                                          (if (x : ℝ) ≤ s then -ell x * d s else -d x * ell s) *
                                            IccExtend hKT.le F s) ∧
                                      (∃ g : ℝ → ℝ,
                                        (∀ x : Icc K T, g x = IntervalC1.velocity (S F) x) ∧
                                        (∀ x : Icc K T, HasDerivWithinAt g
                                          (V₀ x * IntervalC1.value (S F) x + F x)
                                          (Icc K T) (x : ℝ))) ∧
                                      IntervalC1.value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
                                      (IntervalC1.value (S F) ⟨T, hKT.le, le_rfl⟩ * dp T -
                                        IntervalC1.velocity (S F) ⟨T, hKT.le, le_rfl⟩ * d T = 0) ∧
                                      (∀ z : IntervalC1.Jet K T,
                                        (∃ g : ℝ → ℝ,
                                          (∀ x : Icc K T, g x = IntervalC1.velocity z x) ∧
                                          (∀ x : Icc K T, HasDerivWithinAt g
                                            (V₀ x * IntervalC1.value z x + F x)
                                            (Icc K T) (x : ℝ))) →
                                        IntervalC1.value z ⟨K, le_rfl, hKT.le⟩ = 0 →
                                        (IntervalC1.value z ⟨T, hKT.le, le_rfl⟩ * dp T -
                                          IntervalC1.velocity z ⟨T, hKT.le, le_rfl⟩ * d T = 0) →
                                        z = S F)) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      (∀ x : Icc K T, IntervalC1.value (M F) x =
                                        ∫ s in (x : ℝ)..T,
                                          ((s - x) - (s - x) ^ 2 / (2 * (R - x))) *
                                            IccExtend hKT.le F s) ∧
                                      (∃ g : ℝ → ℝ,
                                        (∀ x : Icc K T, g x = IntervalC1.velocity (M F) x) ∧
                                        (∀ x : Icc K T, HasDerivWithinAt g
                                          (IntervalC1.velocity (M F) x / (R - x) +
                                            IntervalC1.value (M F) x / (R - x) ^ 2 + F x)
                                          (Icc K T) (x : ℝ))) ∧
                                      IntervalC1.value (M F) ⟨T, hKT.le, le_rfl⟩ = 0 ∧
                                      IntervalC1.velocity (M F) ⟨T, hKT.le, le_rfl⟩ = 0 ∧
                                      (∀ z : IntervalC1.Jet K T,
                                        (∃ g : ℝ → ℝ,
                                          (∀ x : Icc K T, g x = IntervalC1.velocity z x) ∧
                                          (∀ x : Icc K T, HasDerivWithinAt g
                                            (IntervalC1.velocity z x / (R - x) +
                                              IntervalC1.value z x / (R - x) ^ 2 + F x)
                                            (Icc K T) (x : ℝ))) →
                                        IntervalC1.value z ⟨T, hKT.le, le_rfl⟩ = 0 →
                                        IntervalC1.velocity z ⟨T, hKT.le, le_rfl⟩ = 0 →
                                        z = M F)) ∧
                                    (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
                                      (∀ x : Icc K T, Fhalf x = (R - x) ^ (1 / 2 : ℝ) * F x) ∧
                                      (∀ x : Icc K T, IntervalC1.value (Shat F) x =
                                        (R - x) ^ (-1 / 2 : ℝ) * IntervalC1.value (S Fhalf) x)) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X p₀ (S F) ≤ Cbasic / K * Y p₀ F ∧
                                      X p₀ (M F) ≤ Cbasic / K * Y p₀ F) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X pStar (Shat F - B T hKT F) ≤ Ccmp / R * Y p₀ F ∧
                                      X pStar (M F - Mlim T hKT F) ≤ Ccmp / R * Y p₀ F) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X p₀ (S F) + X p₀ (Shat F) + X p₀ (B T hKT F) ≤
                                        Csame₀ / K * Y p₀ F ∧
                                      X p₀ (M F) + X p₀ (Mlim T hKT F) ≤
                                        Csame₀ / K * Y p₀ F) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X pStar (S F) + X pStar (Shat F) + X pStar (B T hKT F) ≤
                                        CsameStar / K * Y pStar F ∧
                                      X pStar (M F) + X pStar (Mlim T hKT F) ≤
                                        CsameStar / K * Y pStar F) :=

by
  exact _root_.GiantVortex.regular_origin_mixed_green

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

set_option backward.isDefEq.respectTransparency false in

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
          ∃ c₀ cBall cOut ε : ℝ,
            0 < c₀ ∧ c₀ < 1 ∧ 0 < cOut ∧ cOut < cBall ∧ 0 < ε ∧
            ∀ K : ℝ, ∀ hK : K₀ ≤ K,
              let ha : -1 < K := by linarith only [hK₀, hK]
              let w₀ := HalfLineGaussian.weight ha cBall p
              let w₁ := HalfLineGaussian.derivativeWeight ha cBall p
              let State := WithLp 1 ((HalfLineC1.Jet K w₀ w₁) × (HalfLineC1.Jet K w₀ w₁))
              let k : Ici K := ⟨K, le_rfl⟩
              let r := ε * (1 + K) ^ (-p)
              let Cph : J → ℝ := fun β => (interfaceOrbit β.val).1 (-K)
              let I : J → Set ℝ := fun β => {C | |C - Cph β| ≤ c₀ * Cph β}
              let φ : State → Ici K → ℝ := fun z x => HalfLineC1.value z.fst x
              let φp : State → Ici K → ℝ := fun z x => HalfLineC1.velocity z.fst x
              let g : State → Ici K → ℝ := fun z x => HalfLineC1.value z.snd x
              let gp : State → Ici K → ℝ := fun z x => HalfLineC1.velocity z.snd x
              let γ : J → State → Ici K → ℝ := fun β z x => Real.sqrt (β.val : ℝ) * x + g z x
              let γp : J → State → Ici K → ℝ := fun β z x => Real.sqrt (β.val : ℝ) + gp z x
              let Sol : J → ℝ → State → Prop := fun β C z =>
                ‖z‖ ≤ r ∧ φ z k = C ∧
                (∃ v q : ℝ → ℝ,
                  (∀ x : Ici K, v x = φp z x ∧ q x = γp β z x) ∧
                  (∀ x : Ici K,
                    HasDerivWithinAt v
                      (((γ β z x) ^ 2 - (β.val : ℝ)) * φ z x + (β.val : ℝ) * (φ z x) ^ 3)
                      (Ici K) (x : ℝ) ∧
                    HasDerivWithinAt q (2 * γ β z x * (φ z x) ^ 2) (Ici K) (x : ℝ))) ∧
                Tendsto (φ z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                Tendsto (g z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0) ∧
                Tendsto (gp z) (comap (fun x : Ici K => (x : ℝ)) atTop) (𝓝 0)
              let θ : J → State → (Fin 4 → ℝ) := fun β z =>
                ![φ z k, γ β z k, -φp z k, -γp β z k]
              let dθ : State → (Fin 4 → ℝ) := fun z => ![φ z k, g z k, -φp z k, -gp z k]
              let leftData : Ioo (0 : ℝ) 4 → Set (Fin 4 → ℝ) := fun β =>
                {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
                  InterfaceJacobiSolution β U ∧
                  (∃ A : ℝ,
                    Tendsto (fun y : ℝ => U.1 y /
                      (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
                        Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
                  Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
                  z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}
              ∃ Z dZ : J → ℝ → State,
                (∀ β : J,
                  ContDiffOn ℝ 1 (Z β) (I β) ∧ ContinuousOn (dZ β) (I β) ∧
                  (∀ C ∈ I β,
                    0 < C ∧ HasDerivWithinAt (Z β) (dZ β C) (I β) C ∧
                    HasDerivWithinAt (fun t => θ β (Z β t)) (dθ (dZ β C)) (I β) C ∧
                    Sol β C (Z β C) ∧ (∀ z : State, Sol β C z → z = Z β C))) ∧
                ContinuousOn (fun t : J × ℝ => θ t.1 (Z t.1 t.2)) {t | t.2 ∈ I t.1} ∧
                ContinuousOn (fun t : J × ℝ => dθ (dZ t.1 t.2)) {t | t.2 ∈ I t.1} ∧
                (∀ β : J,
                  (∀ x : Ici K,
                    φ (Z β (Cph β)) x = (interfaceOrbit β.val).1 (-(x : ℝ)) ∧
                    γ β (Z β (Cph β)) x = (interfaceOrbit β.val).2 (-(x : ℝ))) ∧
                  Set.range (fun t : ℝ => t • dθ (dZ β (Cph β))) = leftData β.val) ∧
                ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Ccmp Cparam : ℝ, 0 < Ccmp ∧ 0 < Cparam ∧
                    ∃ N : ℕ, ∃ hN : 2 ≤ N,
                      (∀ β : J, ∀ C ∈ I β, ∀ x : Ici K,
                        |φ (dZ β C) x| + |g (dZ β C) x| + (1 + (x : ℝ))⁻¹ *
                          (|φp (dZ β C) x| + |gp (dZ β C) x|) ≤
                          Cparam * HalfLineGaussian.weight ha cOut p x) ∧
                      ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
                        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β.val U,
                        ∀ hmin : (∀ V, RadialAdmissible n β.val V →
                          radialEnergy n β.val U ≤ radialEnergy n β.val V),
                          let R := radialMagneticRadius (hN.trans hn) β.val.property.1 hU hmin
                          let Λ := Clog * Real.sqrt (Real.log R)
                          let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                          let Γ₀p : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
                          let P : ℝ → ℝ := fun η => Γ₀ η - Real.sqrt (β.val : ℝ) * η
                          let Pp : ℝ → ℝ := fun η => Γ₀p η - Real.sqrt (β.val : ℝ)
                          let V₀ : ℝ → ℝ := fun η => (Γ₀ η) ^ 2 - (β.val : ℝ) - 1 / (4 * (R - η) ^ 2)
                          ∃ hKΛ : K < Λ, ∃ hΛR : Λ < R, 2 * Λ < R - 1 ∧
                            let hKR : K < R := hKΛ.trans hΛR
                            ∃ D E : C(Ico K R, ℝ),
                              D ⟨K, le_rfl, hKR⟩ = 1 ∧ (∀ x : Ico K R, 0 < D x) ∧
                              (∃ a : ℝ, 0 < a ∧
                                Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                              ∃ d dp : ℝ → ℝ,
                                (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                                (∀ x : Ico K R,
                                  HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                  HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                                let FinState := (IntervalC1.Jet K Λ) × (IntervalC1.Jet K Λ)
                                let kf : Icc K Λ := ⟨K, le_rfl, hKΛ.le⟩
                                let lf : Icc K Λ := ⟨Λ, hKΛ.le, le_rfl⟩
                                let φn : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.value z.1 x
                                let φnp : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.velocity z.1 x
                                let H : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.value z.2 x
                                let Hp : FinState → Icc K Λ → ℝ := fun z x => IntervalC1.velocity z.2 x
                                let γn : FinState → Icc K Λ → ℝ := fun z x => Γ₀ x + H z x
                                let γnp : FinState → Icc K Λ → ℝ := fun z x => Γ₀p x + Hp z x
                                let Soln : ℝ → FinState → Prop := fun C z =>
                                  IntervalGaussian.jetNorm ha cBall p z.1 +
                                    IntervalGaussian.jetNorm ha cBall p z.2 ≤ r ∧ φn z kf = C ∧
                                  (∃ v q : ℝ → ℝ,
                                    (∀ x : Icc K Λ, v x = φnp z x ∧ q x = γnp z x) ∧
                                    (∀ x : Icc K Λ,
                                      HasDerivWithinAt v
                                        (φnp z x / (R - x) + ((γn z x) ^ 2 - (β.val : ℝ)) * φn z x +
                                          (β.val : ℝ) * (φn z x) ^ 3) (Icc K Λ) (x : ℝ) ∧
                                      HasDerivWithinAt q
                                        (γnp z x / (R - x) + γn z x / (R - x) ^ 2 +
                                          2 * γn z x * (φn z x) ^ 2) (Icc K Λ) (x : ℝ))) ∧
                                  (Real.sqrt (R - Λ) * φn z lf) * dp Λ -
                                    (Real.sqrt (R - Λ) * φnp z lf -
                                      φn z lf / (2 * Real.sqrt (R - Λ))) * d Λ = 0 ∧
                                  H z lf = 0 ∧ Hp z lf = 0
                                let θn : FinState → (Fin 4 → ℝ) := fun z =>
                                  ![φn z kf, γn z kf, -φnp z kf, -γnp z kf]
                                ∃ Zn : ℝ → FinState,
                                  ContDiffOn ℝ 1 Zn (I β) ∧
                                  (∀ C ∈ I β,
                                    Soln C (Zn C) ∧ (∀ z : FinState, Soln C z → z = Zn C) ∧
                                    |φnp (Zn C) kf / C - φp (Z β C) k / C| ≤ Ccmp / R ∧
                                    (∀ x : Icc K Λ,
                                      let xh : Ici K := ⟨(x : ℝ), x.property.1⟩
                                      |φn (Zn C) x - φ (Z β C) xh| + (1 + (x : ℝ))⁻¹ *
                                        |φnp (Zn C) x - φp (Z β C) xh| ≤
                                        Ccmp / R * HalfLineGaussian.weight ha cOut p xh ∧
                                      |γn (Zn C) x - γ β (Z β C) xh - P x| + (1 + (x : ℝ))⁻¹ *
                                        |γnp (Zn C) x - γp β (Z β C) xh - Pp x| ≤
                                        Ccmp / R * HalfLineGaussian.weight ha cOut p xh)) ∧
                                  (⨆ C : I β, ‖θn (Zn C.val) - θ β (Z β C.val)‖) ≤ Ccmp / R :=

by
  exact _root_.GiantVortex.nonlinear_left_trace_chart

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ σ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
        ∀ K : ℝ, K₀ ≤ K →
          (∀ Clog : ℝ, 0 < Clog →
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
                ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                  let T := Clog * Real.sqrt (Real.log R)
                  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                  let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                  let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
                  let H : ℝ → ℝ := fun η => Γ η - Γ₀ η
                  let δ := C * Real.exp (-c₀ * T ^ 2)
                  ∃ hKT : K < T, ∃ hTR : T < R,
                    2 * T < R - 1 ∧ δ ≤ 1 ∧
                    ∀ D E : C(Ico K R, ℝ),
                      D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 →
                      (∃ F G : ℝ → ℝ,
                        (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                        (∀ x : Ico K R,
                          HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                          HasDerivWithinAt G
                            (((Γ₀ x) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                            (Ico K R) (x : ℝ))) →
                      (∃ a : ℝ, 0 < a ∧ Tendsto
                        (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                        (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) →
                      (∀ η ∈ Ico T R,
                        |Φ η| + (1 + η)⁻¹ * |deriv Φ η| ≤ δ) →
                      |H T| + (1 + T)⁻¹ * |deriv H T| ≤ C * R ^ σ * δ ^ 2 ∧
                      |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
                        (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤ C * R ^ σ * δ ^ 2) ∧
          (∀ c₁ : ℝ, 0 < c₁ → c₁ < c₀ →
            ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
              ∃ N : ℕ, ∃ hN : 2 ≤ N,
                ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
                  ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                  ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                    let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                    let T := Clog * Real.sqrt (Real.log R)
                    let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                    let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                    let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                    let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
                    let H : ℝ → ℝ := fun η => Γ η - Γ₀ η
                    let δ := C * Real.exp (-c₀ * T ^ 2)
                    ∃ hKT : K < T, ∃ hTR : T < R,
                      2 * T < R - 1 ∧ δ ≤ 1 ∧
                      ∀ D E : C(Ico K R, ℝ),
                        D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 →
                        (∃ F G : ℝ → ℝ,
                          (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                          (∀ x : Ico K R,
                            HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                            HasDerivWithinAt G
                              (((Γ₀ x) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                              (Ico K R) (x : ℝ))) →
                        (∃ a : ℝ, 0 < a ∧ Tendsto
                          (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                          (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) →
                        (∀ η ∈ Ico T R,
                          |Φ η| + (1 + η)⁻¹ * |deriv Φ η| ≤ δ) →
                        |H T| + (1 + T)⁻¹ * |deriv H T| ≤ C * Real.exp (-c₁ * T ^ 2) ∧
                        |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
                          (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤ C * Real.exp (-c₁ * T ^ 2)) :=

by
  exact _root_.GiantVortex.physical_endpoint_discrepancy

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
          ∃ c₀ cBall ε c : ℝ,
            0 < c₀ ∧ c₀ < 1 ∧ 0 < cBall ∧ 0 < ε ∧ 0 < c ∧
            ∀ K : ℝ, ∀ hK : K₀ ≤ K,
              let ha : -1 < K := by linarith only [hK₀, hK]
              let r := ε * (1 + K) ^ (-p)
              let Cph : Ioo (0 : ℝ) 4 → ℝ := fun β => (interfaceOrbit β).1 (-K)
              let I : Ioo (0 : ℝ) 4 → Set ℝ := fun β => {C | |C - Cph β| ≤ c₀ * Cph β}
              ∃ Cpow : ℝ, 0 < Cpow ∧
                ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Cerr : ℝ, 0 < Cerr ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
                    ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
                      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                        let T := Clog * Real.sqrt (Real.log R)
                        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                        let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                        let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                        let Γ₀p : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
                        let V₀ : ℝ → ℝ := fun η => (Γ₀ η) ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2)
                        ∃ hKT : K < T, ∃ hTR : T < R,
                          2 * T < R - 1 ∧ Φ K ∈ I β ∧
                          Cerr * Real.exp (-c * T ^ 2) ≤ Cpow / R ^ 2 ∧
                          ∃ D E : C(Ico K R, ℝ),
                            D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 ∧
                            (∃ a : ℝ, 0 < a ∧ Tendsto
                              (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                              (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                            ∃ d dp : ℝ → ℝ,
                              (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                              (∀ x : Ico K R,
                                HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                              let State := IntervalC1.Jet K T × IntervalC1.Jet K T
                              let k : Icc K T := ⟨K, le_rfl, hKT.le⟩
                              let t : Icc K T := ⟨T, hKT.le, le_rfl⟩
                              let φ : State → Icc K T → ℝ := fun z x => IntervalC1.value z.1 x
                              let φp : State → Icc K T → ℝ := fun z x => IntervalC1.velocity z.1 x
                              let H : State → Icc K T → ℝ := fun z x => IntervalC1.value z.2 x
                              let Hp : State → Icc K T → ℝ := fun z x => IntervalC1.velocity z.2 x
                              let γ : State → Icc K T → ℝ := fun z x => Γ₀ x + H z x
                              let γp : State → Icc K T → ℝ := fun z x => Γ₀p x + Hp z x
                              let Sol : ℝ → State → Prop := fun C z =>
                                IntervalGaussian.jetNorm ha cBall p z.1 +
                                  IntervalGaussian.jetNorm ha cBall p z.2 ≤ r ∧ φ z k = C ∧
                                (∃ v q : ℝ → ℝ,
                                  (∀ x : Icc K T, v x = φp z x ∧ q x = γp z x) ∧
                                  (∀ x : Icc K T,
                                    HasDerivWithinAt v
                                      (φp z x / (R - x) + ((γ z x) ^ 2 - (β : ℝ)) * φ z x +
                                        (β : ℝ) * (φ z x) ^ 3) (Icc K T) (x : ℝ) ∧
                                    HasDerivWithinAt q
                                      (γp z x / (R - x) + γ z x / (R - x) ^ 2 +
                                        2 * γ z x * (φ z x) ^ 2) (Icc K T) (x : ℝ))) ∧
                                (Real.sqrt (R - T) * φ z t) * dp T -
                                  (Real.sqrt (R - T) * φp z t -
                                    φ z t / (2 * Real.sqrt (R - T))) * d T = 0 ∧
                                H z t = 0 ∧ Hp z t = 0
                              ∃ Z : ℝ → State,
                                ContDiffOn ℝ 1 Z (I β) ∧
                                (∀ C ∈ I β, Sol C (Z C) ∧ ∀ z : State, Sol C z → z = Z C) ∧
                                ∀ x : Icc K T,
                                  |Φ x - φ (Z (Φ K)) x| + (1 + (x : ℝ))⁻¹ *
                                    |deriv Φ x - φp (Z (Φ K)) x| ≤ Cerr * Real.exp (-c * T ^ 2) ∧
                                  |Γ x - γ (Z (Φ K)) x| + (1 + (x : ℝ))⁻¹ *
                                    |deriv Γ x - γp (Z (Φ K)) x| ≤ Cerr * Real.exp (-c * T ^ 2) :=

by
  exact _root_.GiantVortex.physical_no_growing_chart

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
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
  exact _root_.GiantVortex.left_endpoint_residual

end GiantVortex
end

section
open Set
namespace GiantVortex

example
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    (∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      0 < Real.sqrt 2 - ρ ∧ 0 < Real.sqrt (2 * (β : ℝ)) - ρ ∧
        Real.sqrt (2 * (β : ℝ)) - ρ < 2 * (Real.sqrt 2 - ρ)) ∧
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H : ℝ → ℝ := fun y => 1 - U.1 (R + y)
            let S : ℕ → Set ℝ := fun j =>
              (fun y : ℝ =>
                Real.exp ((Real.sqrt 2 - ρ) * (y - K)) * |iteratedDeriv j Γ y| +
                Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * (y - K)) *
                  |iteratedDeriv j H y|) '' Ici K
            (∀ j : ℕ, j ≤ 2 → BddAbove (S j)) ∧
              (∑ j ∈ Finset.range 3, sSup (S j)) ≤ C :=

by exact _root_.GiantVortex.exterior_entry J hJ hJo ρ hρ hgap

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
∀ (J : Set (Ioo (0 : ℝ) 4)), IsCompact J → OrdConnected J →
  ∃ Cphys : ℝ, 0 < Cphys ∧
    ∀ S : Set (ℝ × ℝ), Bornology.IsBounded S →
      ∃ Y₀ : Ioi (0 : ℝ), ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∃ ballRadius : ℝ, 0 < ballRadius ∧ ∃ κ : NNReal, κ < 1 ∧
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                let hn₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (hN.trans hn)
                let R₀ := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let R : Ioi (0 : ℝ) := ⟨R₀,
                  ((radialMagneticRadius_characterization (hN.trans hn) β.property.1
                    hU hmin R₀).mpr rfl).1⟩
                ∀ Y : Ioi (0 : ℝ), (Y₀ : ℝ) ≤ (Y : ℝ) →
                  let E := ExteriorC2Space β Y
                  let ball := Metric.closedBall (0 : E) ballRadius
                  ∃ T : ℝ → ℝ → E → E,
                    (∀ Ahat Bhat : ℝ, ∀ z : E,
                      ExteriorVolterraRelation n hn₀ R
                        (exteriorMagneticCoefficient n hn₀ R Ahat)
                        (exteriorScalarCoefficient β R Bhat) z (T Ahat Bhat z)) ∧
                    (∀ Ahat Bhat : ℝ,
                      ((Ahat, Bhat) ∈ S ∨ |Ahat| + |Bhat| ≤ Cphys) →
                      MapsTo (T Ahat Bhat) ball ball ∧ LipschitzOnWith κ (T Ahat Bhat) ball ∧
                        ∃ z : E, z ∈ ball ∧ T Ahat Bhat z = z ∧ ExteriorEquations R z ∧
                          ExteriorBesselCoefficients n hn₀ R
                            (exteriorMagneticCoefficient n hn₀ R Ahat)
                            (exteriorScalarCoefficient β R Bhat) z) ∧
                    (∀ A B : ℝ, ∀ z w : E,
                      ExteriorEquations R z → ExteriorBesselCoefficients n hn₀ R A B z →
                      ExteriorEquations R w → ExteriorBesselCoefficients n hn₀ R A B w → z = w) ∧
                    ∃ Ahat Bhat : ℝ, ∃ z : E,
                      0 < exteriorMagneticCoefficient n hn₀ R Ahat ∧
                      0 < exteriorScalarCoefficient β R Bhat ∧
                      |Ahat| + |Bhat| ≤ Cphys ∧ z ∈ ball ∧ T Ahat Bhat z = z ∧
                      ExteriorEquations R z ∧
                      ExteriorBesselCoefficients n hn₀ R
                        (exteriorMagneticCoefficient n hn₀ R Ahat)
                        (exteriorScalarCoefficient β R Bhat) z ∧
                      ∀ y : Ici (Y : ℝ),
                        PairedHalfLineC2.fieldG z 0 y =
                          (n : ℝ) / ((R : ℝ) + (y : ℝ)) * U.2 ((R : ℝ) + (y : ℝ)) ∧
                        PairedHalfLineC2.fieldH z 0 y = 1 - U.1 ((R : ℝ) + (y : ℝ)) :=

by exact _root_.GiantVortex.exterior_bessel

end GiantVortex
end

section
open Set MeasureTheory
namespace GiantVortex

example :
∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J → ∀ K : ℝ, 1 ≤ K →
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ A : ℝ, 0 < A ∧
  (∀ R : ℝ, R₀ ≤ R →
    let ω : ℝ → ℝ := fun y => min ((1 + y - K) / (R + K)) 1
    ω K = 1 / (R + K) ∧
    ∀ β ∈ J, ∀ q : ℝ, ∀ ν : Fin 2,
      ((q = Real.sqrt 2 ∧ ν = 1) ∨ (q = Real.sqrt (2 * (β : ℝ)) ∧ ν = 0)) →
      let b : ℝ → ℝ := fun y => Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) *
        ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)
      let d : ℝ → ℝ := fun y => b y - Real.exp (-q * y)
      (∀ y ≥ K, DifferentiableAt ℝ d y ∧ DifferentiableAt ℝ (deriv d) y) ∧
      ∀ j : ℕ, j ≤ 2 →
        (∀ y ≥ K, Real.exp (q * y) * |iteratedDeriv j d y| ≤ A * ω y) ∧
        |iteratedDeriv j d K| ≤ A / R) ∧
  ∀ δ : ℝ, 0 < 4 * δ →
    4 * δ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))) →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, R₀ ≤ R → ∀ β ∈ J, ∀ q : ℝ, ∀ ν : Fin 2,
      ((q = Real.sqrt 2 ∧ ν = 1) ∨ (q = Real.sqrt (2 * (β : ℝ)) ∧ ν = 0)) →
      ∀ F : ℝ → ℝ, ContinuousOn F (Ici K) → ∀ M : ℝ, 0 < M →
      (∀ s ≥ K, |F s| ≤ M * Real.exp (-(q + 4 * δ) * s)) →
      let f : ℝ → ℝ := fun y => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)
      let g : ℝ → ℝ := fun y => ModifiedBessel.I ν.val (q * (R + y))
      let G : ℝ → ℝ → ℝ := fun y s => (R + s) * (f y * g s - g y * f s)
      let P : ℝ → ℝ → ℝ := fun y s => Real.sinh (q * (s - y)) / q
      let d : ℝ → ℝ := fun y =>
        (∫ s in Ici y, G y s * F s) - ∫ s in Ici y, P y s * F s
      (∀ y ≥ K, IntegrableOn (fun s => G y s * F s) (Ici y) ∧
        IntegrableOn (fun s => P y s * F s) (Ici y)) ∧
      (∀ y ≥ K, DifferentiableWithinAt ℝ d (Ici K) y ∧
        DifferentiableWithinAt ℝ (derivWithin d (Ici K)) (Ici K) y) ∧
      ∀ j : ℕ, j ≤ 2 →
        (∀ y ≥ K, |iteratedDerivWithin j d (Ici K) y| ≤
          B * M * min ((1 + y - K) / (R + K)) 1 * Real.exp (-(q + 2 * δ) * y)) ∧
        |iteratedDerivWithin j d (Ici K) K| ≤ B * M / R :=

by exact _root_.GiantVortex.saturating_bessel_comparison

end GiantVortex
end

section
open Set Filter GiantVortex.PairedHalfLineC2 GiantVortex.RightTail
open scoped Topology
namespace GiantVortex

example :
∀ J : Set (Ioo (0 : ℝ) 4), IsCompact (closure J) →
  ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ b : ℝ, 0 < b ∧
  ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N, ∃ L : Ioi (0 : ℝ) → ℕ,
  ∀ β ∈ J, ∃ G H : ℝ, 0 < G ∧ 0 < H ∧
    Tendsto (fun y => (interfaceOrbit β).2 y / (G * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1:ℝ)) ∧
    Tendsto (fun y => (1 - (interfaceOrbit β).1 y) / (H * Real.exp (-Real.sqrt (2*(β:ℝ)) * y)))
      atTop (𝓝 (1:ℝ)) ∧
    let B : Set (ℝ × ℝ) := {z | z.1^2 + z.2^2 < 1}
    let E := ExteriorC2Space β K
    let θ := fun (T : ℝ × ℝ → E) z => cauchyTrace (T z)
    let family := fun (r : Option ℝ) (T : ℝ × ℝ → E) =>
      ContDiffOn ℝ 2 T B ∧ ContDiffOn ℝ 2 (θ T) B ∧
      (∀ z ∈ B, ‖T z‖ ≤ b ∧ volterra r ((G,H)+z) (T z) (T z) ∧
        ∀ v, ‖v‖ ≤ b → volterra r ((G,H)+z) v v → v = T z) ∧
      (∀ z ∈ B, ∀ w ∈ B,
        Real.sqrt ((z.1-w.1)^2 + (z.2-w.2)^2) ≤
          D * Real.sqrt (∑ i, (θ T z i - θ T w i)^2)) ∧
      (∃ V : Set (ℝ × ℝ), IsOpen V ∧ ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ 2 g V ∧
        θ T '' B = {x : Fin 4 → ℝ | (x 1,-x 0) ∈ V ∧ (x 2,x 3) = g (x 1,-x 0)}) ∧
      θ T '' B = {x | ∃ z ∈ B, ∃ v : E, ‖v‖ ≤ b ∧ volterra r ((G,H)+z) v v ∧
        Tendsto (fun y => fieldG v 0 y) atTop (𝓝 0) ∧
        Tendsto (fun y => fieldH v 0 y) atTop (𝓝 0) ∧ x = cauchyTrace v}
    ∃ T : ℝ × ℝ → E, family none T ∧
      (∀ y : Ici (K:ℝ), fieldG (T 0) 0 y = (interfaceOrbit β).2 y ∧
        fieldH (T 0) 0 y = 1 - (interfaceOrbit β).1 y) ∧
      θ T 0 = ![(interfaceOrbit β).1 K, (interfaceOrbit β).2 K,
        deriv (interfaceOrbit β).1 K, deriv (interfaceOrbit β).2 K] ∧
      Set.range (fderiv ℝ (θ T) 0) = interfaceRightData β K ∧
      ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let hnpos := (by decide : 0 < 2).trans_le (hN.trans hn)
        let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius (hN.trans hn) β.property.1 hU hmin,
          ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1⟩
        let Φ := fun y : ℝ => U.1 ((R:ℝ)+y)
        let Γ := fun y : ℝ => (n:ℝ) / ((R:ℝ)+y) * U.2 ((R:ℝ)+y)
        ∃ F : ℝ × ℝ → E, family (some R) F ∧
          (let f := fun z => θ F z - θ T z
           let x : ℝ × ℝ := (1,0)
           let y : ℝ × ℝ := (0,1)
           let d := fun (z h : ℝ × ℝ) => fderiv ℝ f z h
           let dd := fun (z h k : ℝ × ℝ) => fderiv ℝ (fun t => d t h) z k
           ∀ z ∈ B, ‖f z‖ + ‖d z x‖ + ‖d z y‖ + ‖dd z x x‖ + ‖dd z x y‖ + ‖dd z y y‖
             ≤ C / (R:ℝ)) ∧
          ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
            (∀ ε : Ioi (0 : ℝ), L ε ≤ n → |a-G| + |c-H| < (ε:ℝ)) ∧
            let z := (a-G,c-H)
            z ∈ B ∧ ExteriorBesselCoefficients n hnpos R (exteriorMagneticCoefficient n hnpos R a)
              (exteriorScalarCoefficient β R c) (F z) ∧
            (∀ y : Ici (K:ℝ), fieldG (F z) 0 y = Γ y ∧ fieldH (F z) 0 y = 1 - Φ y) ∧
            ![Φ K, Γ K, deriv Φ K, deriv Γ K] = θ F z :=

by exact _root_.GiantVortex.right_tail_manifold

end GiantVortex
end

section
open Set Filter
open scoped Topology
namespace GiantVortex

example :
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

by exact _root_.GiantVortex.right_endpoint_residual

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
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
              ‖V.val‖ ≤ C / R :=

by exact _root_.GiantVortex.fixed_window_quant_rate

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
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

by exact _root_.GiantVortex.boundary_convergence

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ β : Ioo (0 : ℝ) 4,
      (∀ n : ℕ, 1 ≤ n → ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          ∃ R : ℝ, 0 < R ∧
            Tendsto (fun u : ℝ => u⁻¹ * deriv U.2 u) (𝓝[>] 0) (𝓝 (-2 / R^2)) ∧
            Tendsto (fun u : ℝ => (1 - U.2 u) / u^2) (𝓝[>] 0) (𝓝 (1 / R^2)) ∧
            (∀ hn : 2 ≤ n, R = radialMagneticRadius hn β.property.1 hU hmin) ∧
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            IntegrableOn (fun y => (R + y) * h y) (Ioi (-R)) ∧
            IntegrableOn (fun y => (R + y) * j y) (Ioi (-R)) ∧
            radialEnergy n β U = (n : ℝ)^2 / R^2 + (∫ y in Ioi (-R), (R + y) * h y) ∧
            0 = -(n : ℝ)^2 / R^2 + (∫ y in Ioi (-R), (R + y) * j y)) ∧
      let f := (interfaceOrbit β).1
      let g := (interfaceOrbit β).2
      let H := fun y => (deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
      let D := fun y => (g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
      let b := (Iio (0 : ℝ)).indicator (fun _ => (β : ℝ) / 2)
      Integrable (fun y => H y - b y) ∧ Integrable (fun y => y * (H y - b y)) ∧
      Integrable (fun y => D y - b y) ∧ Integrable (fun y => y * (D y - b y)) ∧
      (∫ y : ℝ, H y - b y) = surfaceEnergy β ∧
      2 * (∫ y : ℝ, D y - b y) = surfaceEnergy β :=

by exact _root_.GiantVortex.exact_reduced_densities

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ α : ℝ, 0 < α → α < 1 → ∃ c L₀ : ℝ, 0 < c ∧ 1 ≤ L₀ ∧
      ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let γ := fun u => (n : ℝ) / u * U.2 u
            (∀ u ∈ Ioc 0 (R - L₀),
              (1 + (γ u)^2) / 2 ≤ (γ u)^2 - (β : ℝ) * (1 - (U.1 u)^2)) ∧
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              M < R ∧
              (∫ u in Ioc 0 (R - M), u * ((deriv U.1 u)^2 + (γ u)^2 * (U.1 u)^2 + (U.1 u)^2))
                ≤ C + C * R * Real.exp (-c * M^2) :=

by exact _root_.GiantVortex.core_caccioppoli

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ c : ℝ, 0 < c ∧
      ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              M < R ∧
              |(∫ y in Ioc (-R) (-M), (R + y) * h y) - (β : ℝ) / 4 * (R - M)^2|
                ≤ C + C * R * Real.exp (-c * M^2) ∧
              |(∫ y in Ioc (-R) (-M), (R + y) * j y) - (β : ℝ) / 4 * (R - M)^2|
                ≤ C + C * R * Real.exp (-c * M^2) :=

by exact _root_.GiantVortex.bulk_expansion

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ M : ℝ, 1 ≤ M → 0 < ε M ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            let H := fun y => (deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            let D := fun y => (g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            let K := max K₀ (M + 1)
            let r := fun (d p : ℝ → ℝ) => ∫ y in Ioc (-M) K, ((R + y) * d y - R * p y)
            let E := fun (d p : ℝ → ℝ) => ∫ y in Ioi K, ((R + y) * d y - R * p y)
            M < R ∧
            (∫ y in Ioi (-M), (R + y) * h y) = R * (∫ y in Ioi (-M), H y) + r h H + E h H ∧
            (∫ y in Ioi (-M), (R + y) * j y) = R * (∫ y in Ioi (-M), D y) + r j D + E j D ∧
            |r h H / R| + |r j D / R| < δ ∧ |E h H| + |E j D| ≤ R * ε M :=

by exact _root_.GiantVortex.preliminary_boundary_exterior

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ A K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun η => U.1 (R - η)
            let Γ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
            let f := fun η => (interfaceOrbit β).1 (-η)
            let g := fun η => (interfaceOrbit β).2 (-η)
            let P := fun η => (n : ℝ) / (R - η) - n * (R - η) / R^2 - Real.sqrt β * η
            ∀ η ∈ Icc K (A * Real.sqrt (Real.log R)),
              η < R ∧
              |Φ η - f η| + (1 + η)⁻¹ * |deriv Φ η - deriv f η|
                ≤ C / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
              |Γ η - g η - P η| + (1 + η)⁻¹ * |deriv Γ η - deriv g η - deriv P η|
                ≤ C / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
              |Γ η - g η| + (1 + η)⁻¹ * |deriv Γ η - deriv g η|
                ≤ C / R * (1 + η)^2 :=

by exact _root_.GiantVortex.left_quant_tail_propagation

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H := fun y => 1 - U.1 (R + y)
            let g := (interfaceOrbit β).2
            let h := fun y => 1 - (interfaceOrbit β).1 y
            ∀ y : ℝ, K ≤ y →
              |Γ y - g y| + |deriv Γ y - deriv g y| + |deriv (deriv Γ) y - deriv (deriv g) y| +
              (|H y - h y| + |deriv H y - deriv h y| + |deriv (deriv H) y - deriv (deriv h) y|)
                ≤ C / R * Real.exp (-c * y) :=

by exact _root_.GiantVortex.right_quant_tail_propagation

end GiantVortex
end

section
open MeasureTheory Set
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let h := fun y => (deriv Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let j := fun y => (Γ y)^2 * (Φ y)^2 + (β : ℝ) / 2 * (1 - (Φ y)^2)^2
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            let H := fun y => (deriv f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            let D := fun y => (g y)^2 * (f y)^2 + (β : ℝ) / 2 * (1 - (f y)^2)^2
            ∀ M : ℝ, 1 ≤ M → M ≤ A * Real.sqrt (Real.log R) →
              let E := fun (d p : ℝ → ℝ) => ∫ y in Ioi (-M), (R + y) * (d y - p y)
              M < R ∧ |E h H| + |E j D| ≤ C ∧
              (∫ y in Ioi (-M), (R + y) * h y) =
                R * (∫ y in Ioi (-M), H y) + (∫ y in Ioi (-M), y * H y) + E h H ∧
              (∫ y in Ioi (-M), (R + y) * j y) =
                R * (∫ y in Ioi (-M), D y) + (∫ y in Ioi (-M), y * D y) + E j D :=

by exact _root_.GiantVortex.boundary_exterior_energy

end GiantVortex
end

section
open MeasureTheory Set
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            |radialEnergy n β U - ((n : ℝ)^2 / R^2 + (β : ℝ) / 4 * R^2 + surfaceEnergy β * R)| ≤ C ∧
            |R * (-2 * (n : ℝ)^2 / R^3 + (β : ℝ) / 2 * R + surfaceEnergy β)| ≤ C :=

by exact _root_.GiantVortex.energy_reduction

end GiantVortex
end

section
open MeasureTheory Set
namespace GiantVortex

example :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, 1 ≤ n →
          let F := fun r : ℝ => -2 * (n : ℝ)^2 / r^3 + (β : ℝ) / 2 * r + surfaceEnergy β
          ∃ r : ℝ, 0 < r ∧ F r = 0 ∧ (∀ s : ℝ, 0 < s → F s = 0 → s = r) ∧
          ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            |R - r| ≤ C / R :=

by exact _root_.GiantVortex.sharp_localization

end GiantVortex
end

section
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace GiantVortex

example :
    ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, 0 < β →
    (∃ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U ∧
      ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) ∧
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
    (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
    ContDiffOn ℝ ∞ U.1 (Ioi 0) ∧ ContDiffOn ℝ ∞ U.2 (Ioi 0) ∧
    (∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv U.1) r + r⁻¹ * deriv U.1 r =
        (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 * U.1 r + β * U.1 r * (U.1 r ^ 2 - 1) ∧
      deriv (deriv U.2) r - r⁻¹ * deriv U.2 r = 2 * U.2 r * U.1 r ^ 2) ∧
    (∀ r ∈ Ioi (0 : ℝ), 0 < U.1 r ∧ U.1 r < 1 ∧ 0 < U.2 r ∧ U.2 r < 1 ∧
      0 < deriv U.1 r ∧ deriv U.2 r < 0) ∧
    (∃! c : ℝ, 0 < c ∧
      (fun r => U.1 r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2))) ∧
    (∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u ∈ Ici (1 : ℝ),
      ∑ j ∈ Finset.range 3, (|iteratedDeriv j U.2 u| +
        |iteratedDeriv j (fun s => 1 - U.1 s) u|) ≤ C * Real.exp (-c * u)) :=

by exact _root_.GiantVortex.radial_minimizer_exists

end GiantVortex
end

section
open Set
namespace GiantVortex

example :
    (∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let σ := Real.sqrt 2 * surfaceEnergy β
            |R - (Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ) -
              surfaceEnergy β / (2 * (β : ℝ)))| ≤ C / Real.sqrt (n : ℝ) ∧
            |radialEnergy n β U - (Real.sqrt (β : ℝ) * (n : ℝ) +
              Real.sqrt 2 * surfaceEnergy β * (β : ℝ) ^ (-(1 : ℝ) / 4) *
                Real.sqrt (n : ℝ))| ≤ C ∧
            |radialEnergy n β U - (Real.sqrt (β : ℝ) * (n : ℝ) +
              σ * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ))| ≤ C) ∧
    (∀ β : Ioo (0 : ℝ) 4, (β : ℝ) = 1 → surfaceEnergy β = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n 1 U →
      (∀ V, RadialAdmissible n 1 V → radialEnergy n 1 U ≤ radialEnergy n 1 V) →
        radialEnergy n 1 U = (n : ℝ)) :=

by exact _root_.GiantVortex.main_asymptotics

end GiantVortex
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

example :
    ∀ β : Ioo (0 : ℝ) 4,
    (∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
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
              ‖V.val‖ ≤ C / R) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → ∃! y : ℝ, (interfaceOrbit β).1 y = θ) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ n : ℕ, 1 ≤ n →
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
          (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
            ∃! u : ℝ, 0 < u ∧ U.1 u = θ) ∧
    (∀ y₁ y₂ : ℝ, (interfaceOrbit β).1 y₁ < (interfaceOrbit β).1 y₂ → 0 < y₂ - y₁) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            (∀ θ ∈ Icc ε (1 - ε), ∀ y u : ℝ, (interfaceOrbit β).1 y = θ →
              0 < u → U.1 u = θ → |u - R - y| ≤ C / R) ∧
            (∀ θ₁ θ₂ : ℝ, ε ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 1 - ε →
              ∀ y₁ y₂ u₁ u₂ : ℝ, (interfaceOrbit β).1 y₁ = θ₁ → (interfaceOrbit β).1 y₂ = θ₂ →
              0 < u₁ → U.1 u₁ = θ₁ → 0 < u₂ → U.1 u₂ = θ₂ →
              |(u₂ - u₁) - (y₂ - y₁)| ≤ C / R)) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            a * Real.sqrt (n : ℝ) ≤ R ∧ R ≤ b * Real.sqrt (n : ℝ)) ∧
    (∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H := fun y => 1 - U.1 (R + y)
            let g := (interfaceOrbit β).2
            let h := fun y => 1 - (interfaceOrbit β).1 y
            ∀ y : ℝ, K ≤ y →
              |Γ y - g y| + |deriv Γ y - deriv g y| + |deriv (deriv Γ) y - deriv (deriv g) y| +
              (|H y - h y| + |deriv H y - deriv h y| + |deriv (deriv H) y - deriv (deriv h) y|)
                ≤ C / R * Real.exp (-c * y)) ∧
    (∃ Cβ : ℝ, 0 < Cβ ∧
      (∀ α : Ioo (0 : ℝ) (1 / 3), ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            L < R ^ (α : ℝ) ∧ R ^ (α : ℝ) < R ∧
            ∀ y : ℝ, L ≤ -y → -y ≤ R ^ (α : ℝ) →
              |U.1 (R + y) / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
                Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ ε) ∧
      (∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ y : ℝ, L ≤ -y →
        |(interfaceOrbit β).1 y / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ C / |y| ^ 2)) ∧
    (∃ G H δ C Y : ℝ, 0 < G ∧ 0 < H ∧ 0 < δ ∧ 0 < C ∧ ∀ y : ℝ, Y ≤ y →
      |(interfaceOrbit β).2 y / (G * Real.exp (-Real.sqrt 2 * y)) - 1| +
      |(1 - (interfaceOrbit β).1 y) / (H * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)) - 1| ≤
        C * Real.exp (-δ * y)) :=

by exact _root_.GiantVortex.asymptotic_shape

end GiantVortex
end

#print axioms GiantVortex.InterfaceSolution
#print axioms GiantVortex.interface_exists_unique
#print axioms GiantVortex.Internal.interface_exists_unique_v1
#print axioms GiantVortex.interfaceOrbit
#print axioms GiantVortex.interfaceOrbit_characterization
#print axioms GiantVortex.Internal.interfaceOrbit_characterization_v1
#print axioms GiantVortex.bounded_interface_kernel
#print axioms GiantVortex.Internal.bounded_interface_kernel_v1
#print axioms GiantVortex.interface_uniform_tails
#print axioms GiantVortex.Internal.interface_uniform_tails_v1
#print axioms GiantVortex.CHMOSolution
#print axioms GiantVortex.chmo_transition_layer
#print axioms GiantVortex.Internal.chmo_transition_layer_v1
#print axioms GiantVortex.InterfaceJacobiSolution
#print axioms GiantVortex.interfaceRightData
#print axioms GiantVortex.interface_right_stable
#print axioms GiantVortex.Internal.interface_right_stable_v1
#print axioms GiantVortex.interface_bps_kernel
#print axioms GiantVortex.Internal.interface_bps_kernel_v1
#print axioms GiantVortex.weber_model_well_defined
#print axioms GiantVortex.Internal.weber_model_well_defined_v1
#print axioms GiantVortex.PlanarEnergyLimits.surface_limit_well_defined
#print axioms GiantVortex.PlanarEnergyLimits.canonical_surface_limit_existsUnique
#print axioms GiantVortex.weber_model_scalar_well_defined
#print axioms GiantVortex.weber_model_closed_tail_scalar_well_defined_asymptotics
#print axioms GiantVortex.surfaceEnergy
#print axioms GiantVortex.surfaceEnergy_characterization
#print axioms GiantVortex.Internal.surfaceEnergy_characterization_v1
#print axioms GiantVortex.cutoff_cancellation
#print axioms GiantVortex.Internal.cutoff_cancellation_v1
#print axioms GiantVortex.scaling_virial
#print axioms GiantVortex.Internal.scaling_virial_v1
#print axioms GiantVortex.interface_right_tail_asymptotics
#print axioms GiantVortex.Internal.interface_right_tail_asymptotics_v1
#print axioms GiantVortex.weber_matching
#print axioms GiantVortex.Internal.weber_matching_v1
#print axioms GiantVortex.interface_left_line
#print axioms GiantVortex.Internal.interface_left_line_v1
#print axioms GiantVortex.interface_transfer_existsUnique
#print axioms GiantVortex.Internal.interface_transfer_existsUnique_v1
#print axioms GiantVortex.interfaceTransfer
#print axioms GiantVortex.interfaceTransfer_characterization
#print axioms GiantVortex.Internal.interfaceTransfer_characterization_v1
#print axioms GiantVortex.interface_matching
#print axioms GiantVortex.Internal.interface_matching_v1
#print axioms GiantVortex.IntervalH2
#print axioms GiantVortex.interfaceJacobiPotential
#print axioms GiantVortex.intervalH2_existsUnique_representative
#print axioms GiantVortex.Internal.intervalH2_existsUnique_representative_v1
#print axioms GiantVortex.interface_finite_window_estimate
#print axioms GiantVortex.Internal.interface_finite_window_estimate_v1
#print axioms GiantVortex.interfaceNonlinearRemainder
#print axioms GiantVortex.IntervalH1
#print axioms GiantVortex.RadialAdmissible
#print axioms GiantVortex.radialEnergy
#print axioms GiantVortex.radialMagneticRadius_existsUnique
#print axioms GiantVortex.Internal.radialMagneticRadius_existsUnique_v1
#print axioms GiantVortex.radialMagneticRadius
#print axioms GiantVortex.radialMagneticRadius_characterization
#print axioms GiantVortex.Internal.radialMagneticRadius_characterization_v1
#print axioms GiantVortex.boundary_residual
#print axioms GiantVortex.Internal.boundary_residual_v1
#print axioms GiantVortex.core_gaussian_barrier
#print axioms GiantVortex.Internal.core_gaussian_barrier_v1
#print axioms GiantVortex.coarse_radius_localization
#print axioms GiantVortex.Internal.coarse_radius_localization_v1
#print axioms GiantVortex.core_clearing_out
#print axioms GiantVortex.Internal.core_clearing_out_v1
#print axioms GiantVortex.fixed_window_magnetic
#print axioms GiantVortex.Internal.fixed_window_magnetic_v1
#print axioms GiantVortex.fixed_core_clearing_out
#print axioms GiantVortex.Internal.fixed_core_clearing_out_v1
#print axioms GiantVortex.right_endpoint_compact
#print axioms GiantVortex.Internal.right_endpoint_compact_v1
#print axioms GiantVortex.qualitative_boundary_convergence
#print axioms GiantVortex.Internal.qualitative_boundary_v1
#print axioms GiantVortex.finite_weber_frame
#print axioms GiantVortex.Internal.finite_weber_frame_v1
#print axioms GiantVortex.true_overlap_estimates
#print axioms GiantVortex.Internal.true_overlap_estimates_v1
#print axioms GiantVortex.recessive_selection
#print axioms GiantVortex.Internal.recessive_selection_v1
#print axioms GiantVortex.core_weber_asymptotics
#print axioms GiantVortex.Internal.core_weber_asymptotics_v1
#print axioms GiantVortex.left_weber_projection
#print axioms GiantVortex.Internal.left_weber_projection_v1
#print axioms GiantVortex.left_coefficient_matching
#print axioms GiantVortex.Internal.left_coefficient_matching_v1
#print axioms GiantVortex.regular_origin_well_defined
#print axioms GiantVortex.Internal.regular_origin_well_defined_v1
#print axioms GiantVortex.regular_origin_riccati_bounds
#print axioms GiantVortex.Internal.regular_origin_riccati_bounds_v1
#print axioms GiantVortex.regular_origin_window_coefficients
#print axioms GiantVortex.Internal.regular_origin_window_coefficients_v1
#print axioms GiantVortex.preliminary_radius_localization
#print axioms GiantVortex.Internal.preliminary_radius_localization_v1
#print axioms GiantVortex.regular_origin_comparison
#print axioms GiantVortex.Internal.regular_origin_comparison_v1
#print axioms GiantVortex.IntervalC1.Pair
#print axioms GiantVortex.IntervalC1.jetSubmodule
#print axioms GiantVortex.IntervalC1.Jet
#print axioms GiantVortex.IntervalC1.value
#print axioms GiantVortex.IntervalC1.velocity
#print axioms GiantVortex.IntervalC1.quotient
#print axioms GiantVortex.IntervalC1.sourceNorm
#print axioms GiantVortex.IntervalC1.jetNorm
#print axioms GiantVortex.IntervalGaussian.weight
#print axioms GiantVortex.IntervalGaussian.derivativeWeight
#print axioms GiantVortex.IntervalGaussian.sourceNorm
#print axioms GiantVortex.IntervalGaussian.jetNorm
#print axioms GiantVortex.regular_origin_mixed_green
#print axioms GiantVortex.Internal.regular_origin_mixed_green_v1
#print axioms GiantVortex.HalfLineC1.Pair
#print axioms GiantVortex.HalfLineC1.jetSubmodule
#print axioms GiantVortex.HalfLineC1.Jet
#print axioms GiantVortex.HalfLineC1.value
#print axioms GiantVortex.HalfLineC1.velocity
#print axioms GiantVortex.HalfLineGaussian.weight
#print axioms GiantVortex.HalfLineGaussian.derivativeWeight
#print axioms GiantVortex.nonlinear_left_trace_chart
#print axioms GiantVortex.Internal.nonlinear_left_trace_chart_v1
#print axioms GiantVortex.physical_endpoint_discrepancy
#print axioms GiantVortex.Internal.physical_endpoint_discrepancy_v1
#print axioms GiantVortex.physical_no_growing_chart
#print axioms GiantVortex.Internal.physical_no_growing_chart_v1
#print axioms GiantVortex.left_endpoint_residual
#print axioms GiantVortex.Internal.left_endpoint_residual_v1
#print axioms GiantVortex.exterior_entry
#print axioms GiantVortex.Internal.exterior_entry_v1
#print axioms GiantVortex.ModifiedBessel.I
#print axioms GiantVortex.ModifiedBessel.K
#print axioms GiantVortex.exteriorMagneticDecay
#print axioms GiantVortex.exteriorMagneticGrowth
#print axioms GiantVortex.exteriorScalarDecay
#print axioms GiantVortex.exteriorScalarGrowth
#print axioms GiantVortex.exteriorMagneticGreen
#print axioms GiantVortex.exteriorScalarGreen
#print axioms GiantVortex.exteriorMagneticCoefficient
#print axioms GiantVortex.exteriorScalarCoefficient
#print axioms GiantVortex.ExteriorC2Space
#print axioms GiantVortex.exteriorMagneticRaw
#print axioms GiantVortex.ExteriorBesselCoefficients
#print axioms GiantVortex.ExteriorEquations
#print axioms GiantVortex.ExteriorVolterraRelation
#print axioms GiantVortex.exterior_bessel
#print axioms GiantVortex.Internal.exterior_bessel_v1
#print axioms GiantVortex.saturating_bessel_comparison
#print axioms GiantVortex.Internal.saturating_bessel_comparison_v1
#print axioms GiantVortex.right_tail_manifold
#print axioms GiantVortex.Internal.right_tail_manifold_v1
#print axioms GiantVortex.right_endpoint_residual
#print axioms GiantVortex.Internal.right_endpoint_residual_v1
#print axioms GiantVortex.fixed_window_quant_rate
#print axioms GiantVortex.Internal.fixed_window_quant_rate_v1
#print axioms GiantVortex.boundary_convergence
#print axioms GiantVortex.Internal.boundary_convergence_v1
#print axioms GiantVortex.exact_reduced_densities
#print axioms GiantVortex.Internal.exact_reduced_densities_v1
#print axioms GiantVortex.core_caccioppoli
#print axioms GiantVortex.Internal.core_caccioppoli_v1
#print axioms GiantVortex.bulk_expansion
#print axioms GiantVortex.Internal.bulk_expansion_v1
#print axioms GiantVortex.preliminary_boundary_exterior
#print axioms GiantVortex.Internal.preliminary_boundary_exterior_v1
#print axioms GiantVortex.left_quant_tail_propagation
#print axioms GiantVortex.Internal.left_quant_tail_propagation_v1
#print axioms GiantVortex.right_quant_tail_propagation
#print axioms GiantVortex.Internal.right_quant_tail_propagation_v1
#print axioms GiantVortex.boundary_exterior_energy
#print axioms GiantVortex.Internal.boundary_exterior_energy_v1
#print axioms GiantVortex.energy_reduction
#print axioms GiantVortex.Internal.energy_reduction_v1
#print axioms GiantVortex.sharp_localization
#print axioms GiantVortex.Internal.sharp_localization_v1
#print axioms GiantVortex.radial_minimizer_exists
#print axioms GiantVortex.Internal.radial_minimizer_exists_v1
#print axioms GiantVortex.main_asymptotics
#print axioms GiantVortex.Internal.main_asymptotics_v1
#print axioms GiantVortex.asymptotic_shape
#print axioms GiantVortex.Internal.asymptotic_shape_v1
#print axioms GiantVortex.PlanarEnergyLocal.densityE
#print axioms GiantVortex.BPS.interface_bps_kernel
#print axioms GiantVortex.GroundCutoff.bounded_interface_kernel
#print axioms GiantVortex.Midpoint.interface_uniform_tails
#print axioms GiantVortex.PlanarTailDomain.constant_one_fails_planar_domain
