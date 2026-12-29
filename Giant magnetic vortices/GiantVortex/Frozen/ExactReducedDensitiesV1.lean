module

import GiantVortex.Internal.ExactReducedDensitiesProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 9.2. Reduced energy and virial for every positive degree and the two renormalized planar integrals with first moments. -/
theorem exact_reduced_densities :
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

by exact GiantVortex.Internal.exact_reduced_densities_v1

end GiantVortex
end

