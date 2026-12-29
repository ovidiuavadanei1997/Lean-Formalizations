module

public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual common core parameters from the proved coarse localization theorem. -/

public section
open Set Filter
namespace GiantVortex.EmptyCore

theorem exists_uniform_core_parameters
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ m : ℝ, 0 < m ∧ ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        K < R ∧ 1 ≤ K ∧ 4 ≤ m * K ∧ m ≤ (n : ℝ) / R ^ 2 := by
  obtain ⟨βlo, _, hβlo, _, _, hbound⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  have hsqrt : 0 < Real.sqrt βlo := Real.sqrt_pos.mpr hβlo
  let m := Real.sqrt βlo / 4
  have hm : 0 < m := by dsimp only [m]; positivity
  obtain ⟨Ns, hNs, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ
    (Real.sqrt βlo / 2) (by positivity)
  refine ⟨m, hm, 1 + 4 / m, by positivity, ?_⟩
  intro K hK
  obtain ⟨Nr, hNr, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (eventually_gt_atTop K)
  refine ⟨max Ns Nr, hNs.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius ((hNs.trans (le_max_left Ns Nr)).trans hn) β.property.1 hU hmin
  have hrad : K < R := hr β hβ n ((le_max_right Ns Nr).trans hn) U hU hmin
  have hslope := hs ⟨β, hβ⟩ n ((le_max_left Ns Nr).trans hn) U hU hmin
  have hβbound : Real.sqrt βlo ≤ Real.sqrt (β : ℝ) :=
    Real.sqrt_le_sqrt (hbound β (subset_closure hβ))
  have hKone : 1 ≤ K := (le_add_of_nonneg_right (div_nonneg (by norm_num) hm.le)).trans hK
  have hmK : 4 ≤ m * K := by
    have hh := mul_le_mul_of_nonneg_left hK hm.le
    have hid : m * (1 + 4 / m) = m + 4 := by field_simp [hm.ne']
    rw [hid] at hh
    linarith only [hh, hm]
  refine ⟨hrad, hKone, hmK, ?_⟩
  have hlo := (abs_lt.mp hslope).1
  change m ≤ (n : ℝ) / R ^ 2
  dsimp only [m]
  change -(Real.sqrt βlo / 2) < 2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ) at hlo
  rw [mul_div_assoc] at hlo
  linarith only [hlo, hβbound]

end GiantVortex.EmptyCore
end
