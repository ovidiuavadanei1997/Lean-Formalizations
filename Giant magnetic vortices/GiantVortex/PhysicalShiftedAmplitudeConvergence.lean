module

public import GiantVortex.PhysicalAmplitudeFixedShift
public import GiantVortex.PhysicalAmplitudeLimitPassage
public import GiantVortex.PhysicalAmplitudeUniqueness
public import GiantVortex.ExteriorBesselUniformPhysicalTail
public import GiantVortex.ExteriorBesselVolterraCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two shifted amplitudes belong to the true vortex. Evaluate at a
common shifted point, let the degree grow with that point held fixed, and
then pass to the planar tail. The uniqueness clause identifies the same
amplitudes from any representation of the physical fields. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

private theorem fixed_shift_cutoff {ρ : ℝ} (hρ : 0 < ρ) (C K Y₀ ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, K ≤ Y ∧ Y₀ ≤ Y ∧ C * Real.exp (-(3 * ρ) * Y) < ε := by
  have hd : Tendsto (fun t : ℝ => Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos (by norm_num) hρ)))
  have ht : Tendsto (fun t : ℝ => C * Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul C
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  exact ⟨max K (max Y₀ L), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    hL _ ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem compact_coupling_hull (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hne : J.Nonempty) :
    ∃ L : Set (Ioo (0 : ℝ) 4), IsCompact L ∧ OrdConnected L ∧ J ⊆ L := by
  obtain ⟨a, _, ha⟩ := hJ.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b, _, hb⟩ := hJ.exists_isMaxOn hne continuous_id.continuousOn
  exact ⟨Icc a b, Subtype.isCompact_iff.mpr (by rw [image_subtype_val_Icc]; exact isCompact_Icc),
    ordConnected_Icc, fun _ hx => ⟨ha hx, hb hx⟩⟩

/-- Uniform convergence of the physical shifted amplitudes to the two
positive interface coefficients, for every full minimizer. The identifying
Wronskian limits hold on every sufficiently late ray, and any ray giving
the same physical values yields the same pair. -/
theorem exists_uniform_physical_shifted_amplitude_limits :
    ∃ G H : Ioo (0 : ℝ) 4 → ℝ,
      (∀ β, 0 < G β ∧ 0 < H β) ∧ Continuous G ∧ Continuous H ∧
      (∀ β, Tendsto (fun y : ℝ => (interfaceOrbit β).2 y /
          (G β * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun y : ℝ => (1 - (interfaceOrbit β).1 y) /
          (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y))) atTop (𝓝 (1 : ℝ))) ∧
      ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J →
        ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
          ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let hnpos : 0 < n := (by decide : 0 < 2).trans_le (hN.trans hn)
            let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius (hN.trans hn) β.property.1 hU hmin,
              ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1⟩
            let Γ : ℝ → ℝ := fun t => (n : ℝ) / ((R : ℝ) + t) * U.2 ((R : ℝ) + t)
            let η : ℝ → ℝ := fun t => 1 - U.1 ((R : ℝ) + t)
            ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ |a - G β| + |b - H β| < ε ∧
              (∀ Y : Ioi (0 : ℝ), K ≤ (Y : ℝ) →
                ∃ z : ExteriorC2Space β Y,
                  ExteriorBesselCoefficients n hnpos R (exteriorMagneticCoefficient n hnpos R a)
                    (exteriorScalarCoefficient β R b) z ∧
                  ∀ y : Ici (Y : ℝ), PairedHalfLineC2.fieldG z 0 y = Γ y ∧
                    PairedHalfLineC2.fieldH z 0 y = η y) ∧
              ∀ Y : Ioi (0 : ℝ), ∀ z : ExteriorC2Space β Y, ∀ a' b' : ℝ,
                ExteriorBesselCoefficients n hnpos R (exteriorMagneticCoefficient n hnpos R a')
                  (exteriorScalarCoefficient β R b') z →
                (∀ y : Ici (Y : ℝ), PairedHalfLineC2.fieldG z 0 y = Γ y ∧
                  PairedHalfLineC2.fieldH z 0 y = η y) → a = a' ∧ b = b' := by
  obtain ⟨G, H, hp, hG, hH, hlim, hw⟩ := exists_uniform_physical_window_limits
  refine ⟨G, H, hp, hG, hH, hlim, ?_⟩
  intro J hJ
  by_cases hne : J.Nonempty
  · obtain ⟨L, hL, ho, hs⟩ := compact_coupling_hull J hJ hne
    obtain ⟨ρ, hρ, hgap⟩ := exists_exterior_bessel_spectral_gap L hL (hne.mono hs)
    obtain ⟨K, hK, P, hP, D, _, N₀, hN₀, ht⟩ :=
      exists_uniform_physical_volterra_tail L hL ho ρ hρ hgap
    obtain ⟨C, _, he⟩ := exists_uniform_fixed_shift_amplitude_error ρ hρ
    refine ⟨K, hK, ?_⟩
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨Y₀, _, hw₀⟩ := hw J hJ _ hε3
    obtain ⟨Y, hKY, hY₀, hsmall⟩ := fixed_shift_cutoff hρ
      (C * (17 * D ^ 2 + 7 * D ^ 3)) K Y₀ _ hε3
    have hY := zero_lt_one.trans_le (hK.trans hKY)
    let T : Ioi (0 : ℝ) := ⟨Y, hY⟩
    obtain ⟨N₁, _, hw₁⟩ := hw₀ Y hY₀
    obtain ⟨N₂, _, hr⟩ := exists_uniform_magneticRadius_ge
      (max (2 / ρ) (P * (2 / ρ + Y) / (ε / 3))) (by positivity)
    refine ⟨max N₀ (max N₁ N₂), hN₀.trans (le_max_left _ _), ?_⟩
    intro β hβ n hn U hU hmin hnpos R Γ η
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hgp := exterior_bessel_gap_pointwise L hgap β (hs hβ)
    obtain ⟨hR, hmR, hμR, a, b, ha, hb, hab, htail⟩ := ht β (hs hβ) n hn₀ U hU hmin
    obtain ⟨z, hz, hrel, hfield⟩ := htail T hKY
    refine ⟨a, b, (exteriorMagneticCoefficient_pos_iff n hnpos R a).mp ha,
      (exteriorScalarCoefficient_pos_iff β R b).mp hb, ?_, ?_, ?_⟩
    · have hbig : max (2 / ρ) (P * (2 / ρ + Y) / (ε / 3)) ≤ (R : ℝ) := hr β n hn₂ U hU hmin
      have hx : 2 ≤ ρ * (R : ℝ) := (div_le_iff₀' hρ).mp ((le_max_left _ _).trans hbig)
      have hrsmall : P * (2 / ρ + Y) / (R : ℝ) ≤ ε / 3 :=
        (div_le_iff₀ R.property).mpr ((div_le_iff₀' hε3).mp ((le_max_right _ _).trans hbig))
      have hf := he β R T hgp hR hx n hnpos a b z hrel D P hz hab
      rw [(hfield ⟨Y, le_rfl⟩).1, (hfield ⟨Y, le_rfl⟩).2] at hf
      have hw' : |Real.exp (Real.sqrt 2 * Y) * Γ Y - G β| +
          |Real.exp (Real.sqrt (2 * (β : ℝ)) * Y) * η Y - H β| < ε / 3 :=
        hw₁ β hβ n hn₁ U hU hmin
      have hf' : |a - Real.exp (Real.sqrt 2 * Y) * Γ Y| +
          |b - Real.exp (Real.sqrt (2 * (β : ℝ)) * Y) * η Y| < ε / 3 + ε / 3 :=
        hf.trans_lt (add_lt_add_of_lt_of_le hsmall hrsmall)
      refine (add_le_add (abs_sub_le a (Real.exp (Real.sqrt 2 * Y) * Γ Y) (G β))
        (abs_sub_le b (Real.exp (Real.sqrt (2 * (β : ℝ)) * Y) * η Y) (H β))).trans_lt ?_
      linarith only [hf', hw']
    · intro Z hZ
      obtain ⟨v, _, hv, hval⟩ := htail Z hZ
      exact ⟨v, exteriorVolterraRelation_coefficients hρ β R Z hgp hR hmR hμR n hnpos _ _ v v hv, hval⟩
    · intro Z v a' b' hc' hv
      have hc := exteriorVolterraRelation_coefficients hρ β R T hgp hR hmR hμR n hnpos _ _ z z hrel
      exact physical_shifted_amplitudes_unique hnpos R hc hc' Γ η hfield hv
  · exact ⟨1, le_rfl, fun _ _ => ⟨2, le_rfl, fun β hβ => (hne ⟨β, hβ⟩).elim⟩⟩

end GiantVortex.RadialExterior
end
