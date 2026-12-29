module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
public import GiantVortex.RadialEnergyRepresentativeCongruence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Order.LeftRightNhds

/-! Endpoint-only representative congruence; ordinary infrastructure. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOriginNormalization

theorem radialAdmissible_iff_of_eqOn_positive {n : ℕ} {β : ℝ}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)}
    (hφ : EqOn U.1 V.1 (Ioi 0)) (ha : EqOn U.2 V.2 (Ioi 0)) :
    RadialAdmissible n β U ↔ RadialAdmissible n β V := by
  suffices h : ∀ (U V : (ℝ → ℝ) × (ℝ → ℝ)), EqOn U.1 V.1 (Ioi 0) → EqOn U.2 V.2 (Ioi 0) → RadialAdmissible n β U → RadialAdmissible n β V by exact ⟨h U V hφ ha, h V U hφ.symm ha.symm⟩
  intro U V hφ ha hU
  have hdφ := hφ.deriv isOpen_Ioi
  have hda := ha.deriv isOpen_Ioi
  have hφae : U.1 =ᵐ[volume.restrict (Ioi (0 : ℝ))] V.1 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => hφ hr)
  have haae : U.2 =ᵐ[volume.restrict (Ioi (0 : ℝ))] V.2 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => ha hr)
  have hdφae : deriv U.1 =ᵐ[volume.restrict (Ioi (0 : ℝ))] deriv V.1 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => hdφ hr)
  have hdaae : deriv U.2 =ᵐ[volume.restrict (Ioi (0 : ℝ))] deriv V.2 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => hda hr)
  have hφnear : U.1 =ᶠ[𝓝[>] (0 : ℝ)] V.1 := hφ.eventuallyEq_nhdsWithin
  have hanear : U.2 =ᶠ[𝓝[>] (0 : ℝ)] V.2 := ha.eventuallyEq_nhdsWithin
  have hφtop : U.1 =ᶠ[atTop] V.1 := (eventually_gt_atTop (0 : ℝ)).mono (fun r hr => hφ hr)
  have hatop : U.2 =ᶠ[atTop] V.2 := (eventually_gt_atTop (0 : ℝ)).mono (fun r hr => ha hr)
  have hdens := RadialRepresentativeOrdinary.radial_four_energy_densities_ae (n : ℝ) β hφae hdφae haae hdaae
  rcases hU with ⟨hφC, haC, hlocal, hnonneg, hφ0, ha0, hφInf, haInf, hMag, hGrad, hCoupling, hPotential⟩
  refine ⟨hφC.congr hφ.symm, haC.congr ha.symm, ?_, (fun r hr => ⟨(hφ hr) ▸ (hnonneg r hr).1, (ha hr) ▸ (hnonneg r hr).2⟩), Tendsto.congr' hφnear hφ0, Tendsto.congr' hanear ha0, Tendsto.congr' hφtop hφInf, Tendsto.congr' hatop haInf, hMag.congr_fun_ae hdens.1, hGrad.congr_fun_ae hdens.2.1, hCoupling.congr_fun_ae hdens.2.2.1, hPotential.congr_fun_ae hdens.2.2.2.1⟩
  intro A B hA hAB
  have hsub : Icc A B ⊆ Ioi (0 : ℝ) := fun r hr => hA.trans_le hr.1
  obtain ⟨hφAC, haAC, hφL2, hφD2, haL2, haD2⟩ := hlocal A B hA hAB
  have hφI : EqOn U.1 V.1 (uIcc A B) := fun r hr => hφ (hsub (by simpa only [uIcc_of_le hAB] using hr))
  have haI : EqOn U.2 V.2 (uIcc A B) := fun r hr => ha (hsub (by simpa only [uIcc_of_le hAB] using hr))
  exact ⟨hφAC.congr hφI, haAC.congr haI, (memLp_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hφae)).mp hφL2, (memLp_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hdφae)).mp hφD2, (memLp_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub haae)).mp haL2, (memLp_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hdaae)).mp haD2⟩

theorem positive_ray_derivatives_eqOn {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ioi 0)) :
    EqOn (deriv f) (deriv g) (Ioi 0) ∧
      EqOn (deriv (deriv f)) (deriv (deriv g)) (Ioi 0) := by
  have hd := hfg.deriv isOpen_Ioi
  exact ⟨hd, hd.deriv isOpen_Ioi⟩

theorem radial_equations_iff_of_eqOn_positive {n : ℕ} {β : ℝ}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)}
    (hφ : EqOn U.1 V.1 (Ioi 0)) (ha : EqOn U.2 V.2 (Ioi 0)) :
    (∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv U.1) r + r⁻¹ * deriv U.1 r =
        (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 * U.1 r +
          β * U.1 r * (U.1 r ^ 2 - 1) ∧
      deriv (deriv U.2) r - r⁻¹ * deriv U.2 r =
        2 * U.2 r * U.1 r ^ 2) ↔
    (∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv V.1) r + r⁻¹ * deriv V.1 r =
        (n : ℝ) ^ 2 / r ^ 2 * V.2 r ^ 2 * V.1 r +
          β * V.1 r * (V.1 r ^ 2 - 1) ∧
      deriv (deriv V.2) r - r⁻¹ * deriv V.2 r =
        2 * V.2 r * V.1 r ^ 2) := by
  have hdφ := positive_ray_derivatives_eqOn hφ
  have hda := positive_ray_derivatives_eqOn ha
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  rw [hφ hr, ha hr, hdφ.1 hr, hdφ.2 hr, hda.1 hr, hda.2 hr]

theorem radialEnergy_eq_of_eqOn_positive {n : ℕ} {β : ℝ}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)}
    (hφ : EqOn U.1 V.1 (Ioi 0)) (ha : EqOn U.2 V.2 (Ioi 0)) :
    radialEnergy n β U = radialEnergy n β V := by
  have hdφ := hφ.deriv isOpen_Ioi
  have hda := ha.deriv isOpen_Ioi
  have hφae : U.1 =ᵐ[volume.restrict (Ioi (0 : ℝ))] V.1 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => hφ hr)
  have haae : U.2 =ᵐ[volume.restrict (Ioi (0 : ℝ))] V.2 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => ha hr)
  have hdφae : deriv U.1 =ᵐ[volume.restrict (Ioi (0 : ℝ))] deriv V.1 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => hdφ hr)
  have hdaae : deriv U.2 =ᵐ[volume.restrict (Ioi (0 : ℝ))] deriv V.2 := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => hda hr)
  have hdens := RadialRepresentativeOrdinary.radial_four_energy_densities_ae (n : ℝ) β hφae hdφae haae hdaae
  exact integral_congr_ae hdens.2.2.2.2

theorem full_minimum_iff_of_eqOn_positive {n : ℕ} {β : ℝ}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)}
    (hφ : EqOn U.1 V.1 (Ioi 0)) (ha : EqOn U.2 V.2 (Ioi 0)) :
    (∀ Z, RadialAdmissible n β Z →
      radialEnergy n β U ≤ radialEnergy n β Z) ↔
    (∀ Z, RadialAdmissible n β Z →
      radialEnergy n β V ≤ radialEnergy n β Z) := by
  rw [radialEnergy_eq_of_eqOn_positive hφ ha]

end GiantVortex.RadialOriginNormalization
end
