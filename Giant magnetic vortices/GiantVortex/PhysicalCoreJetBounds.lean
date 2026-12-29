module

public import GiantVortex.RadialUniformCoreJets
public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.PhysicalMagneticDiscrepancyJets
import GiantVortex.RadialFiniteWeberMovingDataThresholds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Gaussian bounds for the actual reflected scalar and magnetic discrepancy.
The magnetic estimate retains both inverse-radius factors in the core remainder.
These are ordinary supporting estimates, with no chart or ball hypothesis. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem magnetic_discrepancy_gaussian_algebra {n R u q q' Z : ℝ}
    (hR : 1 ≤ R) (hu : R / 2 ≤ u) (hn : 0 ≤ n) (hnR : n ≤ 2 * R ^ 2)
    (hZ : 0 ≤ Z) (hq0 : 0 ≤ q) (hq : q ≤ Z / R) (hq' : |q'| ≤ Z / R) :
    |n / u * q| ≤ 4 * Z ∧ |n / u ^ 2 * q - n / u * q'| ≤ 12 * Z := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hupos : 0 < u := (half_pos hRpos).trans_le hu
  have hnu : n / u ≤ 4 * R := by
    apply (div_le_iff₀ hupos).mpr
    nlinarith only [hnR, mul_le_mul_of_nonneg_left hu hRpos.le]
  have hnu2 : n / u ^ 2 ≤ 8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hupos)).mpr
    have hRu : R ^ 2 ≤ (2 * u) ^ 2 :=
      (sq_le_sq₀ hRpos.le (by positivity)).mpr (by linarith only [hu])
    nlinarith only [hnR, hRu]
  have hcancel : 4 * R * (Z / R) = 4 * Z := by field_simp
  have hv : n / u * q ≤ 4 * Z :=
    (mul_le_mul hnu hq hq0 (by positivity)).trans_eq hcancel
  have hd : n / u * |q'| ≤ 4 * Z :=
    (mul_le_mul hnu hq' (abs_nonneg _) (by positivity)).trans_eq hcancel
  have hqZ : q ≤ Z := hq.trans (div_le_self hZ hR)
  have ht : n / u ^ 2 * q ≤ 8 * Z :=
    mul_le_mul hnu2 hqZ hq0 (by norm_num)
  refine ⟨by rwa [abs_of_nonneg (mul_nonneg (div_nonneg hn hupos.le) hq0)], ?_⟩
  calc
    |n / u ^ 2 * q - n / u * q'| ≤ |n / u ^ 2 * q| + |n / u * q'| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (n / u ^ 2 * q) 0 (n / u * q')
    _ = n / u ^ 2 * q + n / u * |q'| := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hn (sq_nonneg _)) hq0),
        abs_mul, abs_of_nonneg (div_nonneg hn hupos.le)]
    _ ≤ 12 * Z := by linarith only [ht, hd]

theorem exists_uniform_physical_core_gaussian
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ : ℝ → ℝ := fun η => U.1 (R - η)
            let H : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η) -
              ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2)
            ∀ η ∈ Icc L (R / 4),
              |Φ η| ≤ A * Real.exp (-a * η ^ 2) ∧
              |deriv Φ η| ≤ (1 + η) * (A * Real.exp (-a * η ^ 2)) ∧
              |H η| ≤ A * Real.exp (-a * η ^ 2) ∧
              |deriv H η| ≤ A * Real.exp (-a * η ^ 2) := by
  obtain ⟨b, hb, _hb1, hbJ⟩ := RadialFiniteWeber.moving_data_coupling_lower J hJ
  obtain ⟨L, hL, a, ha, C, hC, Nc, hNc, hcore⟩ :=
    exists_uniform_core_jet_bounds_le b hb 4 (by norm_num)
  obtain ⟨Ns, hNs, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff
    J hJ 1 (by norm_num)
  refine ⟨max L 1, le_max_right _ _, a, 12 * C, ha, by positivity,
    max Nc Ns, by omega, ?_⟩
  intro β hβ n hn U hU hmin R Φ H η hη
  have hchar := (radialMagneticRadius_characterization (by omega : 2 ≤ n)
    β.property.1 hU hmin R).2 rfl
  have hη1 : 1 ≤ η := (le_max_right _ _).trans hη.1
  have hu : 0 < R - η := by linarith only [hchar.1, hη.2]
  have hR1 : 1 ≤ R := by linarith only [hη1, hη.2]
  have hν : Real.sqrt (β : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [β.property.2]⟩
  have hslope : 2 * ((n : ℝ) / R ^ 2) - Real.sqrt (β : ℝ) < 1 := by
    simpa only [mul_div_assoc] using (abs_lt.mp
      (hs ⟨β, hβ⟩ n ((le_max_right _ _).trans hn) U hU hmin)).2
  have hnR : (n : ℝ) ≤ 2 * R ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hchar.1)).mp (by linarith only [hslope, hν])
  obtain ⟨hscalar, hq0, hq, hqd, _hrest⟩ :=
    hcore n ((le_max_left _ _).trans hn) β (hbJ β hβ) β.property.2.le U hU hmin R
      hchar.1 hchar.2 η ⟨(le_max_left _ _).trans hη.1, hη.2⟩
  let Z := C * Real.exp (-a * η ^ 2)
  have hZ : 0 ≤ Z := mul_nonneg hC.le (Real.exp_pos _).le
  have hqR : U.2 (R - η) - (1 - (R - η) ^ 2 / R ^ 2) ≤ Z / R :=
    hq.trans (div_le_div_of_nonneg_left hZ hchar.1
      (by nlinarith only [mul_nonneg hchar.1.le (show 0 ≤ η by linarith only [hη1])]))
  have hmag := magnetic_discrepancy_gaussian_algebra hR1
    (show R / 2 ≤ R - η by linarith only [hη.2, hchar.1]) (Nat.cast_nonneg n) hnR hZ hq0 hqR hqd
  have haU := (RadialVariation.classical_equations_of_minimum (by omega : 1 ≤ n) hU hmin).2.1
  have hda := (haU.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu)
  have hH : H η = (n : ℝ) / (R - η) * (U.2 (R - η) - (1 - (R - η) ^ 2 / R ^ 2)) :=
    magnetic_discrepancy_value hchar.1.ne' (by linarith only [hu])
  have hHd : deriv H η = (n : ℝ) / (R - η) ^ 2 *
      (U.2 (R - η) - (1 - (R - η) ^ 2 / R ^ 2)) -
      (n : ℝ) / (R - η) * deriv (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) (R - η) := by
    rw [deriv_magnetic_remainder hda]
    exact magnetic_discrepancy_deriv hchar.1.ne' (by linarith only [hu]) hda.hasDerivAt
  have hΦ0 : 0 ≤ Φ η := (hU.2.2.2.1 (R - η) hu).1
  have hηp : 0 < 1 + η := by linarith only [hη1]
  have hΦ : |Φ η| ≤ Z := by
    rw [abs_of_nonneg hΦ0]
    linarith only [hscalar, div_nonneg (abs_nonneg (deriv Φ η)) hηp.le]
  have hΦd : |deriv Φ η| ≤ (1 + η) * Z := by
    have hh : |deriv Φ η| / (1 + η) ≤ Z := by linarith only [hscalar, hΦ0]
    simpa only [mul_comm] using (div_le_iff₀ hηp).mp hh
  have hZA : Z ≤ 12 * C * Real.exp (-a * η ^ 2) := by
    calc
      Z ≤ 12 * Z := by linarith only [hZ]
      _ = _ := by dsimp only [Z]; ring
  refine ⟨hΦ.trans hZA, hΦd.trans (mul_le_mul_of_nonneg_left hZA hηp.le), ?_, ?_⟩
  · rw [hH]
    have hh : 4 * Z ≤ 12 * Z := by linarith only [hZ]
    exact (hmag.1.trans hh).trans_eq (by dsimp only [Z]; ring)
  · rw [hHd]
    exact hmag.2.trans_eq (by dsimp only [Z]; ring)

end GiantVortex.RadialCore
end
