module

public import GiantVortex.RadialSharpTrialEnergy
public import GiantVortex.RadialBoundedCouplingRadius
public import GiantVortex.RadialVariablePotentialBound
public import GiantVortex.RadialLocalizationEnergyAlgebra
public import GiantVortex.RadialLocalizationAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform energy-defect control for every actual full radial minimizer. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialLocalization

theorem exists_uniform_energy_defect (b : ℝ) (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ N : ℕ, 2 ≤ N ∧ ∀ L : ℝ, 2 ≤ L →
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        let R₀ := Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
        (R / R₀ - (R / R₀)⁻¹) ^ 2 ≤
          C * (1 / Real.sqrt (n : ℝ) + 1 / L + L ^ 2 / (n : ℝ)) := by
  obtain ⟨CE, hCE, henergy⟩ := RadialTrial.exists_uniform_energy_upper_bound_le B hB
  obtain ⟨_cR, _hcR, CR, hCR, N, hN, hscale⟩ :=
    RadialCore.exists_uniform_coarse_radius_bounds_le b hb B hB
  obtain ⟨CT, hCT, hsharp⟩ := RadialTrial.exists_uniform_sharp_energy_upper_bound b hb B hB
  let A : ℝ := B * CR / 2
  let G : ℝ := B * CE * CR
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨2 * (CT + A + G + 1) / Real.sqrt b, by positivity, N, hN, ?_⟩
  intro L hL n hn β hbβ hβB U hU hmin R hR hE
  have hn2 : 2 ≤ n := hN.trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hβ : 0 < β := hb.trans_le hbβ
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  let R₀ : ℝ := Real.sqrt 2 * β ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
  have hR₀ : 0 < R₀ := reference_radius_pos hβ hnpos
  have hR₀sq : R₀ ^ 2 = 2 * (n : ℝ) / Real.sqrt β := reference_radius_sq hβ hnpos.le
  have hcoarse := (hscale n hn β hbβ hβB U hU hmin R hR hE).2
  have hcut := RadialCore.variable_potential_energy_bound_of_minimum hn2 hβ hU hmin hR hE hL
  have hbound := refined_energy_bound hnpos hβ.le hβB hLpos hCE.le hCR.le
    (henergy n (by omega) β hβ.le hβB U hmin) hcoarse hcut
  have hbound' : (n : ℝ) ^ 2 / R ^ 2 + β / 4 * R ^ 2 ≤
      radialEnergy n β U + A * (n : ℝ) / L + G * L ^ 2 := by
    convert hbound using 1; dsimp [A, G]; ring
  have hupper := hsharp n (by omega) β hbβ hβB U hmin
  have hid := energy_defect hnpos hβ hR hR₀ hR₀sq
  have hweighted : Real.sqrt β * (n : ℝ) / 2 * (R / R₀ - (R / R₀)⁻¹) ^ 2 ≤
      CT * Real.sqrt (n : ℝ) + A * (n : ℝ) / L + G * L ^ 2 := by
    linarith only [hbound', hupper, hid]
  have hcoef : Real.sqrt b * (n : ℝ) / 2 ≤ Real.sqrt β * (n : ℝ) / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbβ) hnpos.le)
      (by norm_num)
  have hweak := (mul_le_mul_of_nonneg_right hcoef (sq_nonneg (R / R₀ - (R / R₀)⁻¹))).trans hweighted
  exact defect_le_three_errors hnpos (Real.sqrt_pos.mpr hb) hCT.le hA hG hLpos hweak

end GiantVortex.RadialLocalization
end
