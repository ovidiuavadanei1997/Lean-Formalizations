module

public import GiantVortex.RadialAdmissibleVariation
public import GiantVortex.PositiveRayLocalAE
public import GiantVortex.Frozen.RadialEnergyV1

/-! Minimality against signed compact perturbations, derived using admissible
absolute-value competitors and the actual energy integral. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

theorem admissible_energy_integrable {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U) :
    IntegrableOn (fun r : ℝ =>
      (n : ℝ) ^ 2 / (2 * r) * (deriv U.2 r) ^ 2 + r * (deriv U.1 r) ^ 2 +
      (n : ℝ) ^ 2 / r * (U.2 r) ^ 2 * (U.1 r) ^ 2 +
      β / 2 * r * (1 - (U.1 r) ^ 2) ^ 2) (Ioi 0) := by
  rcases hU with ⟨_, _, _, _, _, _, _, _, hM, hG, hC, hV⟩
  exact ((hM.add hG).add hC).add hV

theorem compact_replacement_energy_integrable {n : ℕ} {β A B : ℝ}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U) (hA : 0 < A)
    (hVφ : ContinuousOn V.1 (Icc A B)) (hVa : ContinuousOn V.2 (Icc A B))
    (hdφ : MemLp (deriv V.1) 2 (volume.restrict (Icc A B)))
    (hda : MemLp (deriv V.2) 2 (volume.restrict (Icc A B)))
    (heφ : EqOn U.1 V.1 (Ioi 0 \ Icc A B))
    (hea : EqOn U.2 V.2 (Ioi 0 \ Icc A B)) :
    IntegrableOn (fun r : ℝ =>
      (n : ℝ) ^ 2 / (2 * r) * (deriv V.2 r) ^ 2 + r * (deriv V.1 r) ^ 2 +
      (n : ℝ) ^ 2 / r * (V.2 r) ^ 2 * (V.1 r) ^ 2 +
      β / 2 * r * (1 - (V.1 r) ^ 2) ^ 2) (Ioi 0) := by
  obtain ⟨hM, hG, hC, hP⟩ := compact_energy_integrabilities (n : ℝ) β hA hVφ hVa hdφ hda
  apply integrableOn_of_eqOn_outside (admissible_energy_integrable hU)
    (((hM.add hG).add hC).add hP)
  intro r hr
  simp only [Pi.add_apply, heφ hr, hea hr, deriv_eq_of_eqOn_outside heφ hr,
    deriv_eq_of_eqOn_outside hea hr]

theorem signed_perturb_eqOn_outside {f ψ : ℝ → ℝ} {A B : ℝ} (t : ℝ)
    (hs : tsupport ψ ⊆ Icc A B) : EqOn f (fun r => f r + t * ψ r) (Ioi 0 \ Icc A B) := by
  intro r hr
  have hz : ψ r = 0 := image_eq_zero_of_notMem_tsupport (fun h => hr.2 (hs h))
  simp only [hz, mul_zero, add_zero]

theorem signed_perturb_energy_integrable {n : ℕ} {β A B : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} {ψ χ : ℝ → ℝ} (t : ℝ)
    (hU : RadialAdmissible n β U) (hA : 0 < A) (hAB : A ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Icc A B)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ Icc A B) :
    IntegrableOn (fun r : ℝ =>
      (n : ℝ) ^ 2 / (2 * r) * (deriv (fun s => U.2 s + t * χ s) r) ^ 2 +
      r * (deriv (fun s => U.1 s + t * ψ s) r) ^ 2 +
      (n : ℝ) ^ 2 / r * (U.2 r + t * χ r) ^ 2 * (U.1 r + t * ψ r) ^ 2 +
      β / 2 * r * (1 - (U.1 r + t * ψ r) ^ 2) ^ 2) (Ioi 0) := by
  have hlocalφ := perturb_local_h1 t hAB (hU.2.2.1 A B hA hAB).1
    (hU.2.2.1 A B hA hAB).2.2.1 (hU.2.2.1 A B hA hAB).2.2.2.1 hψ hcψ
  have hlocala := perturb_local_h1 t hAB (hU.2.2.1 A B hA hAB).2.1
    (hU.2.2.1 A B hA hAB).2.2.2.2.1 (hU.2.2.1 A B hA hAB).2.2.2.2.2 hχ hcχ
  exact compact_replacement_energy_integrable
    (V := (fun r => U.1 r + t * ψ r, fun r => U.2 r + t * χ r)) (B := B) hU hA
    ((hU.1.mono (fun _ hx => lt_of_lt_of_le hA hx.1)).add
      (continuousOn_const.mul hψ.continuous.continuousOn))
    ((hU.2.1.mono (fun _ hx => lt_of_lt_of_le hA hx.1)).add
      (continuousOn_const.mul hχ.continuous.continuousOn))
    hlocalφ.2.2 hlocala.2.2
    (signed_perturb_eqOn_outside t hsψ) (signed_perturb_eqOn_outside t hsχ)

theorem minimum_le_signed_perturb_on_interval {n : ℕ} {β A B : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} {ψ χ : ℝ → ℝ} (t : ℝ)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hA : 0 < A) (hAB : A ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Icc A B)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ Icc A B) :
    radialEnergy n β U ≤ radialEnergy n β
      (fun r => U.1 r + t * ψ r, fun r => U.2 r + t * χ r) := by
  have hlocalφ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :=
    perturb_local_h1 t hab (hU.2.2.1 a b ha hab).1
      (hU.2.2.1 a b ha hab).2.2.1 (hU.2.2.1 a b ha hab).2.2.2.1 hψ hcψ
  have hlocala (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :=
    perturb_local_h1 t hab (hU.2.2.1 a b ha hab).2.1
      (hU.2.2.1 a b ha hab).2.2.2.2.1 (hU.2.2.1 a b ha hab).2.2.2.2.2 hχ hcχ
  have hI := signed_perturb_energy_integrable t hU hA hAB hψ hcψ hsψ hχ hcχ hsχ
  have hAbs := admissible_abs_perturb_on_interval t hU hA hAB hψ hcψ hsψ hχ hcχ hsχ
  refine (hmin _ hAbs).trans ?_
  apply integral_mono_ae (admissible_energy_integrable hAbs) hI
  filter_upwards [abs_deriv_le_ae_positive (fun a b ha hab => (hlocalφ a b ha hab).1),
    abs_deriv_le_ae_positive (fun a b ha hab => (hlocala a b ha hab).1),
    ae_restrict_mem measurableSet_Ioi] with r hφ ha hr
  exact RadialFirstVariationOrdinary.abs_radial_density_le (n : ℝ) β r _ _ _ _ _ _ hr hφ ha

end GiantVortex.RadialVariation
end
