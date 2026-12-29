module

public import GiantVortex.RadialReducedVirialIdentity
public import GiantVortex.RadialCoreMassBound
public import GiantVortex.RadialCoreReducedMass
public import GiantVortex.RadialReducedDensityIntegrals
public import GiantVortex.ThreeRegionIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact assembly of the fixed-core, bridge, and exterior virial bounds.
All analytic estimates in this ordinary lemma remain explicit inputs. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialLocalization

theorem virial_residual_of_core_and_exterior {n : ℕ} (hn : 2 ≤ n)
    (β : Ioo (0 : ℝ) 4) {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {R L K A c D C rate : ℝ} (hL : 0 < L) (hLR : L < R) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hc : 0 < c) (hD : 0 ≤ D) (hC : 0 ≤ C) (hrate : 0 < rate)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hgauss : ∀ u ∈ Ioc (0 : ℝ) (R - L),
      u * U.1 u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2))
    (hd : deriv U.1 (R - L) ≤ D)
    (hbridge : ∀ u ∈ Ioc (R - L) (R + K), |(n : ℝ) / u * U.2 u| ≤ D)
    (hmag : ∀ u ∈ Ioi (R + K), (n : ℝ) / u * U.2 u ≤ C * Real.exp (-rate * (u - (R + K))))
    (hscalar : ∀ u ∈ Ioi (R + K), 1 - U.1 u ≤ C * Real.exp (-rate * (u - (R + K)))) :
    |(n : ℝ) ^ 2 / R ^ 2 - (β : ℝ) * R ^ 2 / 4| ≤
      ((R - L) * D + (β : ℝ) * (A * R * (∫ t in Ici L, Real.exp (-c * t ^ 2)))) +
      (D ^ 2 + 2) * (R + K) * (K + L) +
      9 * C ^ 2 * ((R + K) / (2 * rate) + 1 / (2 * rate) ^ 2) + 2 * L * R := by
  have hR : 0 < R := hL.trans hLR
  have hr : 0 < R - L := sub_pos.mpr hLR
  have hρ : 0 < R + K := add_pos_of_pos_of_nonneg hR hK
  have hrρ : R - L ≤ R + K := by linarith only [hL, hK]
  let f : ℝ → ℝ := fun u => (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
    (β : ℝ) / 2 * u * (1 - U.1 u ^ 2) ^ 2
  have hUcopy := hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCoupling, hPotential⟩ := hUcopy
  have hf : IntegrableOn f (Ioi 0) := hCoupling.add hPotential
  have hpos : ∀ u ∈ Ioi 0, 0 ≤ f u := by
    intro u hu
    dsimp only [f]
    have hu0 : 0 ≤ u := hu.le
    have hβ0 := β.property.1.le
    positivity
  have hmass := RadialCore.core_mass_le_gaussian_moment hU hA hc hR.le hL hLR.le hgauss
  have hcore := RadialCore.core_reduced_density_error_le hn β.property.1 hU hmin hr hD hd hmass
  have hbridgeInt := RadialDensity.bridge_integral_le β.property.1 β.property.2.le hU hmin hr hrρ hbridge
  rw [show R + K - (R - L) = K + L by ring] at hbridgeInt
  have htail := RadialDensity.exterior_integral_le β.property.1 β.property.2.le hU hmin hρ hC hrate hmag hscalar
  have hsplit := three_region_integral_error_le hf hr.le hrρ hpos hcore hbridgeInt htail
  have hv : (∫ u in Ioi (0 : ℝ), f u) = (n : ℝ) ^ 2 / R ^ 2 :=
    RadialScalingOrdinary.coupling_potential_identity_of_radius hn β hU hmin hR hE
  rw [hv] at hsplit
  have hbulk : |(β : ℝ) * (R - L) ^ 2 / 4 - (β : ℝ) * R ^ 2 / 4| ≤ 2 * L * R := by
    have hs : 0 ≤ R ^ 2 - (R - L) ^ 2 := by nlinarith only [hL, hLR, sq_nonneg L]
    have heq : (β : ℝ) * (R - L) ^ 2 / 4 - (β : ℝ) * R ^ 2 / 4 =
        -((β : ℝ) / 4 * (R ^ 2 - (R - L) ^ 2)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg β.property.1.le (by norm_num)) hs)]
    have h1 := mul_le_mul_of_nonneg_right (show (β : ℝ) / 4 ≤ 1 by linarith only [β.property.2]) hs
    nlinarith only [h1, sq_nonneg L]
  exact (abs_sub_le ((n : ℝ) ^ 2 / R ^ 2) ((β : ℝ) * (R - L) ^ 2 / 4)
    ((β : ℝ) * R ^ 2 / 4)).trans (add_le_add hsplit hbulk)

end GiantVortex.RadialLocalization
end
