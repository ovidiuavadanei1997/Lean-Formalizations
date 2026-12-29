module

public import GiantVortex.ExteriorEntryRates
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import GiantVortex.RadialMinimizerEnergyUpperBound
import Mathlib.Tactic.Linarith

/-! Common spectral margins and eventual radial domains for the Bessel argument.
The constants precede the coupling and every full radial minimizer. -/

public section
open Set
namespace GiantVortex.RadialExterior

/-- Compactness chooses the retained spectral gap on a nonempty parameter set. -/
theorem exists_exterior_bessel_spectral_gap
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hne : J.Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧
      4 * ρ < sInf (Set.range (fun β : J =>
        min (Real.sqrt (2 * (β.val : ℝ)))
          (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))) := by
  have hc : Continuous (fun β : Ioo (0 : ℝ) 4 =>
      min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ)))) :=
    ((continuous_apply 0).comp InterfaceSpectralRates.continuous_mass).min
      (continuous_const.sub
        ((continuous_apply 0).comp InterfaceSpectralRates.continuous_mass))
  obtain ⟨βmin, hβmin, hmin⟩ := hJ.exists_isMinOn hne hc.continuousOn
  have hpos := lt_min (InterfaceSpectralRates.mass_pos βmin 0)
    (sub_pos.mpr (InterfaceSpectralRates.mass_lt_twice_sqrt_two βmin 0))
  have hle : min (Real.sqrt (2 * (βmin : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (βmin : ℝ))) ≤
      sInf (Set.range (fun β : J => min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))) :=
    le_csInf ⟨_, Set.mem_range_self (⟨βmin, hβmin⟩ : J)⟩
      (fun x hx => let ⟨β, hβ⟩ := hx; hβ ▸ hmin β.property)
  exact ⟨min (Real.sqrt (2 * (βmin : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (βmin : ℝ))) / 8,
    div_pos hpos (by norm_num), by
      linarith only [hle, show 0 < min (Real.sqrt (2 * (βmin : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (βmin : ℝ))) from hpos]⟩

/-- The literal infimum gap controls both pointwise gaps without weakening either. -/
theorem exterior_bessel_gap_pointwise
    (J : Set (Ioo (0 : ℝ) 4)) {ρ : ℝ}
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))))
    (β : Ioo (0 : ℝ) 4) (hβ : β ∈ J) :
    4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) := by
  exact hgap.trans_le (csInf_le
    ⟨0, fun x hx => let ⟨b, hb⟩ := hx
      hb ▸ le_min (InterfaceSpectralRates.mass_pos b.val 0).le
        (sub_nonneg.mpr (InterfaceSpectralRates.mass_lt_twice_sqrt_two b.val 0).le)⟩
    (Set.mem_range_self (⟨β, hβ⟩ : J)))

/-- The canonical radius eventually exceeds any fixed positive target,
uniformly over all valid couplings and every full radial minimizer. -/
theorem exists_uniform_magneticRadius_ge (T : ℝ) (hT : 0 < T) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        T ≤ radialMagneticRadius (hN.trans hn) β.property.1 hU hmin := by
  obtain ⟨c, hc, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound
  obtain ⟨N, hN⟩ := exists_nat_ge (T ^ 2 / c)
  refine ⟨max 2 N, le_max_left _ _, fun β n hn U hU hmin => ?_⟩
  have hR := (radialMagneticRadius_characterization
    ((le_max_left 2 N).trans hn) β.property.1 hU hmin _).mpr rfl
  exact (sq_le_sq₀ hT.le hR.1.le).mp
    ((show T ^ 2 ≤ c * (n : ℝ) from by
      simpa only [mul_comm] using (div_le_iff₀ hc).mp
        (hN.trans (by exact_mod_cast (le_max_right 2 N).trans hn))).trans
      (hlower n ((le_max_left 2 N).trans hn) β β.property.1 β.property.2.le
        U hU hmin _ hR.1 hR.2))

/-- The same positive margin bounds both actual rates in [rho,4] and leaves
one common strict 3*rho margin in each reduced-rate difference. -/
theorem exterior_bessel_rate_margins
    (J : Set (Ioo (0 : ℝ) 4)) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))))
    (β : Ioo (0 : ℝ) 4) (hβ : β ∈ J) :
    ρ ≤ Real.sqrt 2 ∧ Real.sqrt (2 : ℝ) ≤ 4 ∧
      ρ ≤ Real.sqrt (2 * (β : ℝ)) ∧ Real.sqrt (2 * (β : ℝ)) ≤ 4 ∧
      3 * ρ < Real.sqrt 2 - ρ ∧
      3 * ρ < Real.sqrt (2 * (β : ℝ)) - ρ ∧
      3 * ρ < 2 * (Real.sqrt 2 - ρ) - (Real.sqrt (2 * (β : ℝ)) - ρ) := by
  have hm := (exterior_entry_rate_gap J hρ hgap β hβ).1
  obtain ⟨hμ, hmμ⟩ := lt_min_iff.mp (exterior_bessel_gap_pointwise J hgap β hβ)
  exact ⟨by linarith only [hm, hρ],
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩,
    by linarith only [hμ, hρ],
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩,
    by linarith only [hm], by linarith only [hμ], by linarith only [hmμ]⟩

/-- A single compact-parameter choice places every later radial argument of
every full minimizer in the large-argument domain, with uniform reciprocal bounds. -/
theorem exists_uniform_exterior_bessel_domain
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hne : J.Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧
      4 * ρ < sInf (Set.range (fun β : J =>
        min (Real.sqrt (2 * (β.val : ℝ)))
          (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))) ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N, ∃ Ydomain : ℝ, 0 < Ydomain ∧
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      ∀ Y : ℝ, Ydomain ≤ Y → ∀ y : ℝ, Y ≤ y → ∀ s : ℝ, R + y ≤ s →
        1 ≤ R ∧ 1 ≤ R + y ∧
        1 ≤ Real.sqrt 2 * (R + y) ∧
        1 ≤ Real.sqrt (2 * (β : ℝ)) * (R + y) ∧
        1 ≤ Real.sqrt 2 * s ∧ 1 ≤ Real.sqrt (2 * (β : ℝ)) * s ∧
        R⁻¹ ≤ 1 ∧ (R + y)⁻¹ ≤ 1 ∧ s⁻¹ ≤ 1 := by
  obtain ⟨ρ, hρ, hgap⟩ := exists_exterior_bessel_spectral_gap J hJ hne
  obtain ⟨N, hN, hRadius⟩ := exists_uniform_magneticRadius_ge (max 1 ρ⁻¹)
    (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨ρ, hρ, hgap, N, hN, 1, zero_lt_one, ?_⟩
  intro β hβ n hn U hU hmin R Y hY y hy s hs
  have hRbound := hRadius β n hn U hU hmin
  change max 1 ρ⁻¹ ≤ R at hRbound
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hRbound
  have hRρ : 1 ≤ ρ * R := (inv_le_iff_one_le_mul₀' hρ).mp
    ((le_max_right _ _).trans hRbound)
  obtain ⟨hρm, _, hρμ, _, _, _, _⟩ := exterior_bessel_rate_margins J hρ hgap β hβ
  have hd (q t : ℝ) (hq : ρ ≤ q) (ht : R ≤ t) : 1 ≤ q * t :=
    hRρ.trans (mul_le_mul hq ht (zero_le_one.trans hR1) (hρ.le.trans hq))
  have hRu : R ≤ R + y := le_add_of_nonneg_right ((zero_le_one.trans hY).trans hy)
  have hu1 : 1 ≤ R + y := hR1.trans hRu
  have hs1 : 1 ≤ s := hu1.trans hs
  exact ⟨hR1, hu1, hd _ _ hρm hRu, hd _ _ hρμ hRu,
    hd _ _ hρm (hRu.trans hs), hd _ _ hρμ (hRu.trans hs),
    inv_le_one_of_one_le₀ hR1, inv_le_one_of_one_le₀ hu1, inv_le_one_of_one_le₀ hs1⟩

end GiantVortex.RadialExterior
end
