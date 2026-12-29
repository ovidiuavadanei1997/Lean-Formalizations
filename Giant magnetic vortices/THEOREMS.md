# The 53 numbered results

Each link opens the complete Lean statement and its proof reference. The second link opens the implementation. The numbering follows the shared counter in the author-supplied manuscript. Definitions and remarks use that counter too. See the [source record](verification/results.json) and [reading conventions](docs/ERRATA-AND-DEVIATIONS.md).

The Palomar comparison covers Theorems 1.1 and 1.2, Proposition 2.1, Theorem 3.3 and two supporting uniqueness results. The [library audit](verification/Statements.lean) checks every row below.

## Section 1

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Theorem 1.1 | Sharp magnetic-radius and string-tension asymptotics | [`main_asymptotics`](GiantVortex/Frozen/MainAsymptoticsV1.lean) | [Proof](GiantVortex/Internal/MainAsymptoticsProviderV1.lean) |
| Theorem 1.2 | Asymptotic shape, level sets and endpoint tails | [`asymptotic_shape`](GiantVortex/Frozen/AsymptoticShapeV1.lean) | [Proof](GiantVortex/Internal/AsymptoticShapeProviderV1.lean) |

## Section 2

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Proposition 2.1 | Existence and qualitative properties of radial minimizers | [`radial_minimizer_exists`](GiantVortex/Frozen/RadialMinimizerExistenceV1.lean) | [Proof](GiantVortex/Internal/RadialMinimizerExistenceProviderV1.lean) |

## Section 3

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Theorem 3.2 | Cited CHMO transition-layer existence, uniqueness and monotonicity | [`chmo_transition_layer`](GiantVortex/Frozen/CHMOTheoremV1.lean) | [Proof](GiantVortex/Internal/CHMOTheoremProviderV1.lean) |
| Theorem 3.3 | Normalized interface existence, uniqueness, monotonicity and Hamiltonian | [`interface_exists_unique`](GiantVortex/Frozen/InterfaceTheoremV1.lean) | [Proof](GiantVortex/Internal/InterfaceProviderV1.lean) |
| Lemma 3.4 | Parameter-uniform interface tails and continuous dependence | [`interface_uniform_tails`](GiantVortex/Frozen/InterfaceUniformTailsV1.lean) | [Proof](GiantVortex/Internal/InterfaceUniformTailsProviderV1.lean) |
| Lemma 3.5 | Right stable subspace of the interface linearization | [`interface_right_stable`](GiantVortex/Frozen/InterfaceRightStableV1.lean) | [Proof](GiantVortex/Internal/InterfaceRightStableProviderV1.lean) |
| Lemma 3.6 | Normalized recessive line at the left endpoint | [`interface_left_line`](GiantVortex/Frozen/InterfaceLeftLineV1.lean) | [Proof](GiantVortex/Internal/InterfaceLeftLineProviderV1.lean) |
| Lemma 3.7 | Bounded interface kernel consists of translations | [`bounded_interface_kernel`](GiantVortex/Frozen/BoundedInterfaceKernelV1.lean) | [Proof](GiantVortex/Internal/BoundedInterfaceKernelProviderV1.lean) |
| Lemma 3.8 | Trivial normalized kernel at the BPS point | [`interface_bps_kernel`](GiantVortex/Frozen/InterfaceBPSKernelV1.lean) | [Proof](GiantVortex/Internal/InterfaceBPSKernelProviderV1.lean) |
| Proposition 3.9 | Nondegeneracy and uniform maximal matching rank | [`interface_matching`](GiantVortex/Frozen/InterfaceMatchingV1.lean) | [Proof](GiantVortex/Internal/InterfaceMatchingProviderV1.lean) |

## Section 4

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Proposition 4.1 | Coarse localization of the magnetic radius | [`coarse_radius_localization`](GiantVortex/Frozen/CoarseRadiusLocalizationV1.lean) | [Proof](GiantVortex/Internal/CoarseRadiusLocalizationProviderV1.lean) |
| Lemma 4.2 | Gaussian barrier in the magnetic core | [`core_gaussian_barrier`](GiantVortex/Frozen/CoreGaussianBarrierV1.lean) | [Proof](GiantVortex/Internal/CoreGaussianBarrierProviderV1.lean) |
| Lemma 4.3 | Clearing-out and core estimates | [`core_clearing_out`](GiantVortex/Frozen/CoreClearingOutV1.lean) | [Proof](GiantVortex/Internal/CoreClearingOutProviderV1.lean) |
| Corollary 4.5 | Fixed clearing-out estimate | [`fixed_core_clearing_out`](GiantVortex/Frozen/FixedCoreClearingOutV1.lean) | [Proof](GiantVortex/Internal/FixedCoreClearingOutProviderV1.lean) |
| Lemma 4.6 | Fixed-window magnetic estimates | [`fixed_window_magnetic`](GiantVortex/Frozen/FixedWindowMagneticV1.lean) | [Proof](GiantVortex/Internal/FixedWindowMagneticProviderV1.lean) |
| Lemma 4.7 | Superconducting endpoint for compactness limits | [`right_endpoint_compact`](GiantVortex/Frozen/RightEndpointCompactV1.lean) | [Proof](GiantVortex/Internal/RightEndpointCompactProviderV1.lean) |
| Lemma 4.8 | Qualitative centered convergence to the interface | [`qualitative_boundary_convergence`](GiantVortex/Frozen/QualitativeBoundaryV1.lean) | [Proof](GiantVortex/Internal/QualitativeBoundaryProviderV1.lean) |

## Section 5

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Lemma 5.1 | Coefficients in the true radial overlap equation | [`true_overlap_estimates`](GiantVortex/Frozen/TrueOverlapEstimatesV1.lean) | [Proof](GiantVortex/Internal/TrueOverlapEstimatesProviderV1.lean) |
| Lemma 5.2 | Finite radial Weber frame and WKB estimates | [`finite_weber_frame`](GiantVortex/Frozen/FiniteWeberFrameV1.lean) | [Proof](GiantVortex/Internal/FiniteWeberFrameProviderV1.lean) |
| Lemma 5.3 | Origin regularity selects the recessive branch | [`recessive_selection`](GiantVortex/Frozen/RecessiveSelectionV1.lean) | [Proof](GiantVortex/Internal/RecessiveSelectionProviderV1.lean) |
| Proposition 5.4 | Core Weber asymptotics under a coefficient-convergence premise | [`core_weber_asymptotics`](GiantVortex/Frozen/CoreWKBV1.lean) | [Proof](GiantVortex/Internal/CoreWKBProviderV1.lean) |

## Section 6

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Lemma 6.1 | Weber matching for a perturbed scalar equation | [`weber_matching`](GiantVortex/Frozen/WeberMatchingV1.lean) | [Proof](GiantVortex/Internal/WeberMatchingProviderV1.lean) |
| Lemma 6.4 | Convergence of finite left Weber projections | [`left_weber_projection`](GiantVortex/Frozen/LeftProjectionV1.lean) | [Proof](GiantVortex/Internal/LeftProjectionProviderV1.lean) |
| Corollary 6.5 | Identification of the left matching coefficient | [`left_coefficient_matching`](GiantVortex/Frozen/LeftCoefficientMatchingV1.lean) | [Proof](GiantVortex/Internal/LeftCoefficientMatchingProviderV1.lean) |

## Section 7

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Proposition 7.1 | Positive exponential coefficients in the interface right tail | [`interface_right_tail_asymptotics`](GiantVortex/Frozen/InterfaceRightTailAsymptoticsV1.lean) | [Proof](GiantVortex/Internal/InterfaceRightTailAsymptoticsProviderV1.lean) |

## Section 8

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Lemma 8.1 | Uniform entry estimates for exterior tails | [`exterior_entry`](GiantVortex/Frozen/ExteriorEntryV1.lean) | [Proof](GiantVortex/Internal/ExteriorEntryProviderV1.lean) |
| Proposition 8.2 | Exterior Bessel Volterra contraction and actual-vortex coefficients | [`exterior_bessel`](GiantVortex/Frozen/ExteriorBesselV1.lean) | [Proof](GiantVortex/Internal/ExteriorBesselProviderV1.lean) |
| Lemma 8.4 | Saturating global comparison of Bessel and planar tails | [`saturating_bessel_comparison`](GiantVortex/Frozen/SaturatingBesselComparisonV1.lean) | [Proof](GiantVortex/Internal/SaturatingBesselComparisonProviderV1.lean) |
| Lemma 8.5 | Two-parameter manifold of radial and planar right tails | [`right_tail_manifold`](GiantVortex/Frozen/RightTailManifoldV1.lean) | [Proof](GiantVortex/Internal/RightTailManifoldProviderV1.lean) |

## Section 9

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Lemma 9.1 | Virial identity from minimizer dilation | [`scaling_virial`](GiantVortex/Frozen/ScalingVirialV1.lean) | [Proof](GiantVortex/Internal/ScalingVirialProviderV1.lean) |
| Lemma 9.2 | Exact reduced energy, virial and interface surface identities | [`exact_reduced_densities`](GiantVortex/Frozen/ExactReducedDensitiesV1.lean) | [Proof](GiantVortex/Internal/ExactReducedDensitiesProviderV1.lean) |
| Lemma 9.3 | Core Caccioppoli bounds | [`core_caccioppoli`](GiantVortex/Frozen/CoreCaccioppoliV1.lean) | [Proof](GiantVortex/Internal/CoreCaccioppoliProviderV1.lean) |
| Corollary 9.4 | Bulk density expansion at logarithmic cutoffs | [`bulk_expansion`](GiantVortex/Frozen/BulkExpansionV1.lean) | [Proof](GiantVortex/Internal/BulkExpansionProviderV1.lean) |
| Lemma 9.5 | Qualitative boundary/exterior density comparison | [`preliminary_boundary_exterior`](GiantVortex/Frozen/PreliminaryBoundaryExteriorV1.lean) | [Proof](GiantVortex/Internal/PreliminaryBoundaryExteriorProviderV1.lean) |
| Lemma 9.6 | Bounded-error localization before quantitative comparison | [`preliminary_radius_localization`](GiantVortex/Frozen/PreliminaryRadiusLocalizationV1.lean) | [Proof](GiantVortex/Internal/PreliminaryRadiusLocalizationProviderV1.lean) |

## Section 10

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Lemma 10.1 | Difference equation and radial boundary residual | [`boundary_residual`](GiantVortex/Frozen/BoundaryResidualV1.lean) | [Proof](GiantVortex/Internal/BoundaryResidualProviderV1.lean) |
| Lemma 10.2 | Finite-window linear estimate with projected endpoint data | [`interface_finite_window_estimate`](GiantVortex/Frozen/InterfaceFiniteWindowEstimateV1.lean) | [Proof](GiantVortex/Internal/InterfaceFiniteWindowEstimateProviderV1.lean) |
| Lemma 10.3 | Logarithmic derivative of the regular-origin scalar solution | [`regular_origin_comparison`](GiantVortex/Frozen/RegularOriginComparisonV1.lean) | [Proof](GiantVortex/Internal/RegularOriginComparisonProviderV1.lean) |
| Lemma 10.5 | Mixed left Green operators and comparison estimates | [`regular_origin_mixed_green`](GiantVortex/Frozen/RegularOriginMixedGreenV1.lean) | [Proof](GiantVortex/Internal/RegularOriginMixedGreenProviderV1.lean) |
| Lemma 10.6 | Nonlinear left trace chart | [`nonlinear_left_trace_chart`](GiantVortex/Frozen/NonlinearLeftTraceChartV1.lean) | [Proof](GiantVortex/Internal/NonlinearLeftTraceChartProviderV1.lean) |
| Lemma 10.7 | Endpoint discrepancy for the physical vortex | [`physical_endpoint_discrepancy`](GiantVortex/Frozen/PhysicalEndpointDiscrepancyV1.lean) | [Proof](GiantVortex/Internal/PhysicalEndpointDiscrepancyProviderV1.lean) |
| Lemma 10.8 | Physical no-growing left trace chart | [`physical_no_growing_chart`](GiantVortex/Frozen/PhysicalNoGrowingChartV1.lean) | [Proof](GiantVortex/Internal/PhysicalNoGrowingChartProviderV1.lean) |
| Corollary 10.9 | Projected left endpoint residual estimate | [`left_endpoint_residual`](GiantVortex/Frozen/LeftEndpointResidualV1.lean) | [Proof](GiantVortex/Internal/LeftEndpointResidualProviderV1.lean) |
| Corollary 10.10 | Projected right endpoint residual estimate | [`right_endpoint_residual`](GiantVortex/Frozen/RightEndpointResidualV1.lean) | [Proof](GiantVortex/Internal/RightEndpointResidualProviderV1.lean) |
| Lemma 10.11 | Quantitative rate on every fixed window | [`fixed_window_quant_rate`](GiantVortex/Frozen/FixedWindowQuantRateV1.lean) | [Proof](GiantVortex/Internal/FixedWindowQuantRateProviderV1.lean) |
| Theorem 10.12 | Parameter-uniform quantitative boundary convergence | [`boundary_convergence`](GiantVortex/Frozen/BoundaryConvergenceV1.lean) | [Proof](GiantVortex/Internal/BoundaryConvergenceProviderV1.lean) |

## Section 11

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Lemma 11.1 | Propagation of quantitative comparison through the left tail | [`left_quant_tail_propagation`](GiantVortex/Frozen/LeftQuantTailPropagationV1.lean) | [Proof](GiantVortex/Internal/LeftQuantTailPropagationProviderV1.lean) |
| Lemma 11.2 | Propagation of quantitative comparison through the right tail | [`right_quant_tail_propagation`](GiantVortex/Frozen/RightQuantTailPropagationV1.lean) | [Proof](GiantVortex/Internal/RightQuantTailPropagationProviderV1.lean) |

## Section 12

| Result | Subject | Lean declaration | Proof |
|---|---|---|---|
| Lemma 12.1 | Bounded-error boundary and exterior density comparison | [`boundary_exterior_energy`](GiantVortex/Frozen/BoundaryExteriorEnergyV1.lean) | [Proof](GiantVortex/Internal/BoundaryExteriorEnergyProviderV1.lean) |
| Lemma 12.2 | Cancellation of the artificial splitting point | [`cutoff_cancellation`](GiantVortex/Frozen/CutoffCancellationV1.lean) | [Proof](GiantVortex/Internal/CutoffCancellationProviderV1.lean) |
| Proposition 12.3 | Reduced energy and first-variation identities with bounded error | [`energy_reduction`](GiantVortex/Frozen/EnergyReductionV1.lean) | [Proof](GiantVortex/Internal/EnergyReductionProviderV1.lean) |
| Corollary 12.4 | Sharp comparison of the magnetic radius with the reduced zero | [`sharp_localization`](GiantVortex/Frozen/SharpLocalizationV1.lean) | [Proof](GiantVortex/Internal/SharpLocalizationProviderV1.lean) |

