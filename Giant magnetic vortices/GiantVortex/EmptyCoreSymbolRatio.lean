module

public import GiantVortex.EmptyCorePotentialBounds
public import GiantVortex.EmptyCoreGaugeRatio
public import GiantVortex.EmptyCoreCoefficientCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full-core symbol derivative estimate, before choosing actual uniform parameters. -/

public section
open Set
namespace GiantVortex.EmptyCore

theorem potential_jet_pos (n : ℕ) (hn : 1 ≤ n) {R K m u : ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) (hu : u ∈ Ioc 0 (R - K)) :
    0 < 2 * ((n : ℝ) / u - n * u / R ^ 2) *
      ((n : ℝ) / u ^ 2 + n / R ^ 2) - 1 / (2 * u ^ 3) := by
  have hη : 1 ≤ R - u := by linarith only [hu.2, hK]
  have hKη : K ≤ R - u := by linarith only [hu.2]
  have hA : 4 ≤ ((n : ℝ) / R ^ 2) * (R - u) :=
    hmK.trans ((mul_le_mul_of_nonneg_left hKη hm.le).trans
      (mul_le_mul_of_nonneg_right hslope (by linarith only [hη])))
  apply potential_derivative_pos hu.1 (gauge_radius_ge_of_distance hu.1 hη hA)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ (n : ℝ) / R ^ 2 := by positivity
  have heq : ((n : ℝ) / u ^ 2 + n / R ^ 2) * u ^ 2 = n + (n / R ^ 2) * u ^ 2 := by
    field_simp [hu.1.ne']
  rw [heq]
  exact hn'.trans (le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg u)))

theorem symbol_jet_ratio (n : ℕ) (hn : 1 ≤ n) {β R K m u : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) (hu : u ∈ Ioc 0 (R - K)) :
    let Γ := (n : ℝ) / u - n * u / R ^ 2
    let V := Γ ^ 2 - β - 1 / (4 * u ^ 2)
    let π := Real.sqrt V
    let Vp := 2 * Γ * ((n : ℝ) / u ^ 2 + n / R ^ 2) - 1 / (2 * u ^ 3)
    0 < Vp / (2 * π) ∧ (Vp / (2 * π)) / π ^ 2 ≤ (16 / m) / (1 + (R - u)) ^ 2 := by
  dsimp only
  have hV := potential_pos_of_coarse_slope n hβ hm hK hmK hslope hu
  have hπ := Real.sqrt_pos.mpr hV
  have hπsq := Real.sq_sqrt hV.le
  have hVp := potential_jet_pos n hn hm hK hmK hslope hu
  constructor
  · exact div_pos hVp (mul_pos (by norm_num) hπ)
  · apply symbol_derivative_ratio_le
      (Γ := (n : ℝ) / u - n * u / R ^ 2) (Γp := (n : ℝ) / u ^ 2 + n / R ^ 2)
      (by positivity) hπ hm (by linarith only [hK, hu.2])
    · rw [hπsq]
      have hl := potential_ge_half_gauge_sq n hβ hm hK hmK hslope hu
      linarith only [hl]
    · apply gauge_derivative_scaled_le_of_slope (Nat.cast_nonneg n) _ hu.1 hslope
      linarith only [hu.1, hu.2, hK]
    · exact sub_le_self _ (one_div_nonneg.mpr (mul_nonneg (by norm_num) (pow_nonneg hu.1.le 3)))

end GiantVortex.EmptyCore
end
