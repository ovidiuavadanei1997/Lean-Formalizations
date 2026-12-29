module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.MainTaylor
import GiantVortex.MainSurfaceBound
import GiantVortex.RadialLeadingRadius
import GiantVortex.RadialUniformRadiusEventually
import GiantVortex.Frozen.PreliminaryRadiusLocalizationV1
import GiantVortex.Frozen.EnergyReductionV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set Filter
namespace GiantVortex.MainExpansion

private theorem scale_lower {n b L : ℝ} (hn : 0 < n) (hb : 0 < b) (hb4 : b ≤ 4)
    (hl : 0 < L) (hs : L ^ 2 = 2 * n / Real.sqrt b) : Real.sqrt n ≤ L := by
  have h : Real.sqrt b ≤ 2 := by
    exact (sq_le_sq₀ (Real.sqrt_nonneg b) (by norm_num : (0 : ℝ) ≤ 2)).mp (by
      rw [Real.sq_sqrt hb.le]
      linarith only [hb4])
  apply (sq_le_sq₀ (Real.sqrt_nonneg n) hl.le).mp
  rw [Real.sq_sqrt hn.le, hs, le_div_iff₀ (Real.sqrt_pos.mpr hb), mul_comm]
  exact mul_le_mul_of_nonneg_right h hn.le

private theorem displacement {n b R L s A m : ℝ} (hn : 0 < n)
    (hm : 0 < m) (hmb : m ≤ b) (hR : 0 < R)
    (hscale : Real.sqrt n ≤ 2 * R)
    (h : |R * (s + 2 * b * (R - L))| ≤ A) :
    |R - (L - s / (2 * b))| ≤ A / m / Real.sqrt n := by
  have hb := hm.trans_le hmb
  have hid : R * (s + 2 * b * (R - L)) = (R - (L - s / (2 * b))) * (2 * R * b) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_of_pos (show 0 < 2 * R * b by positivity)] at h
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hn), le_div_iff₀ hm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hscale hmb hm.le (by positivity))
    (abs_nonneg _)).trans h

/-- Both estimates with the reference radius left factored in the surface term. -/
theorem uniform_remainders (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (hc : OrdConnected J) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let L := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
          |R - (L - surfaceEnergy β / (2 * (β : ℝ)))| ≤ C / Real.sqrt (n : ℝ) ∧
          |radialEnergy n β U - (Real.sqrt (β : ℝ) * (n : ℝ) + surfaceEnergy β * L)| ≤ C := by
  obtain ⟨m, hm, _, hlow⟩ := RadialFiniteWeber.moving_data_coupling_lower J hJ
  obtain ⟨D, hD, N₁, h₁, hloc⟩ := preliminary_radius_localization J hJ hc
  obtain ⟨E, hE, N₂, _, hred⟩ := energy_reduction J hJ hc
  obtain ⟨S, hS, hbound⟩ := compact_surface_bound J hJ
  obtain ⟨N₃, _, hlarge⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (eventually_ge_atTop D)
  let N := max N₁ (max N₂ N₃)
  have hN : 2 ≤ N := h₁.trans (le_max_left _ _)
  let C₁ := (E + 22 * D ^ 2) / m
  let C₂ := E + 9 * D ^ 2 + S * D
  have hC : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨max C₁ C₂, hC.trans_le (le_max_left _ _), N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let L := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
  obtain ⟨hn₁, hn₂, hn₃⟩ := (show N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n by
    simpa only [N, max_le_iff] using hn)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hN.trans hn))
  have hR : 0 < R := ((radialMagneticRadius_characterization
    (hN.trans hn) β.property.1 hU hmin R).mpr rfl).1
  have hDR : D ≤ R := hlarge β hβ n hn₃ U hU hmin
  have hL : 0 < L := RadialLocalization.reference_radius_pos β.property.1 hn0
  have hsq : L ^ 2 = 2 * (n : ℝ) / Real.sqrt (β : ℝ) :=
    RadialLocalization.reference_radius_sq β.property.1 hn0.le
  have hd : |R - L| ≤ D := (hloc β hβ n hn₁ U hU hmin).1
  obtain ⟨he, hv⟩ := hred β hβ n hn₂ U hU hmin
  obtain ⟨hvar, ht⟩ := reduced_taylor β.property.1 β.property.2.le hsq hL hR hDR hd
    (hbound β hβ) hv he
  have hscale : Real.sqrt (n : ℝ) ≤ 2 * R :=
    (scale_lower hn0 β.property.1 β.property.2.le hL hsq).trans
      (by linarith only [hDR, (abs_le.mp hd).1])
  exact ⟨(displacement hn0 hm (hlow β hβ) hR hscale hvar).trans
    (div_le_div_of_nonneg_right (le_max_left C₁ C₂) (Real.sqrt_nonneg _)),
    ht.trans (le_max_right C₁ C₂)⟩

end GiantVortex.MainExpansion
end
