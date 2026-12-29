module

public import GiantVortex.RadialUniformEnergyDefect
public import GiantVortex.RadialLocalizationThreshold
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both limits in Proposition 4.1 from the sharp trial and variable-cutoff energy gap. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.Internal

theorem coarse_radius_localization_v1 :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let R₀ := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
        |R / R₀ - 1| < ε ∧ |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| < ε := by
  intro J hJ _hJord ε hε
  obtain ⟨b, hb, hβb⟩ := hJ.exists_forall_le' continuous_subtype_val.continuousOn
    (fun β _ => β.property)
  obtain ⟨B₀, hB₀⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ β ∈ J, (β : ℝ) ≤ B := by
    intro β hβ
    exact (hB₀ ⟨β, hβ, rfl⟩).trans (le_max_right _ _)
  obtain ⟨C, hC, N₀, hN₀, hdefect⟩ := RadialLocalization.exists_uniform_energy_defect b hb B hB
  let k : ℝ := 10 * Real.sqrt B
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hkpos : 0 < 1 + k := by positivity
  let δ : ℝ := min (1 / 2) (ε / (1 + k))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hkpos)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδden : δ * (1 + k) ≤ ε := (le_div_iff₀ hkpos).mp (min_le_right _ _)
  have hδeps : δ ≤ ε := by
    have h := mul_nonneg hδ.le hk
    nlinarith only [hδden, h]
  have hmagSmall : k * δ < ε := by nlinarith only [hδden, hδ]
  obtain ⟨L, hL, N₁, hN₁, hsmall⟩ := RadialLocalization.exists_cutoff_degree_threshold hC hδ
  refine ⟨max N₀ N₁, hN₀.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hN₀.trans hn₀
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let R := radialMagneticRadius hn2 β.property hU hmin
  have hR := (radialMagneticRadius_characterization hn2 β.property hU hmin R).mpr rfl
  let R₀ : ℝ := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
  have hR₀ : 0 < R₀ := RadialLocalization.reference_radius_pos β.property hnpos
  have hR₀sq : R₀ ^ 2 = 2 * (n : ℝ) / Real.sqrt (β : ℝ) :=
    RadialLocalization.reference_radius_sq β.property hnpos.le
  have hx : 0 < R / R₀ := div_pos hR.1 hR₀
  have hdef := hdefect L hL n hn₀ β (hβb β hβ) (hβB β hβ) U hU hmin R hR.1 hR.2
  have hdeflt : (R / R₀ - (R / R₀)⁻¹) ^ 2 < δ ^ 2 := hdef.trans_lt (hsmall n hn₁)
  have habsdef : |R / R₀ - (R / R₀)⁻¹| < δ :=
    (sq_lt_sq₀ (abs_nonneg _) hδ.le).mp (by simpa only [sq_abs] using hdeflt)
  have hrerr : |R / R₀ - 1| < δ := (RadialLocalization.relative_error_le_defect hx).trans_lt habsdef
  have hinv := RadialLocalization.inverse_square_relative_bound (hrerr.le.trans hδhalf)
  have hratio := RadialLocalization.magnetic_coefficient_ratio hnpos β.property hR.1 hR₀ hR₀sq
  have hmag : |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| ≤ k * |R / R₀ - 1| := by
    rw [hratio,
      show Real.sqrt (β : ℝ) * (R / R₀)⁻¹ ^ 2 - Real.sqrt (β : ℝ) =
        Real.sqrt (β : ℝ) * ((R / R₀)⁻¹ ^ 2 - 1) by ring,
      abs_mul, abs_of_pos (Real.sqrt_pos.mpr β.property)]
    calc
      Real.sqrt (β : ℝ) * |(R / R₀)⁻¹ ^ 2 - 1| ≤ Real.sqrt (β : ℝ) * (10 * |R / R₀ - 1|) :=
        mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt B * (10 * |R / R₀ - 1|) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hβB β hβ)) (by positivity)
      _ = k * |R / R₀ - 1| := by dsimp [k]; ring
  change |R / R₀ - 1| < ε ∧ |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| < ε
  exact ⟨hrerr.trans_le hδeps,
    (hmag.trans (mul_le_mul_of_nonneg_left hrerr.le hk)).trans_lt hmagSmall⟩

end GiantVortex.Internal
end
