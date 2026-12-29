module

public import GiantVortex.EmptyCorePotentialAlgebra
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform core positivity from a coarse lower slope, with no sharp localization premise. -/

public section
open Set
namespace GiantVortex.EmptyCore

theorem potential_ge_half_gauge_sq (n : ℕ) {β R K m u : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) (hu : u ∈ Ioc 0 (R - K)) :
    ((n : ℝ) / u - n * u / R ^ 2) ^ 2 / 2 ≤
      ((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2) := by
  have hKη : K ≤ R - u := by linarith only [hu.2]
  have hη : 1 ≤ R - u := hK.trans hKη
  have hRu : u < R := by linarith only [hη]
  have hA : 4 ≤ ((n : ℝ) / R ^ 2) * (R - u) :=
    hmK.trans ((mul_le_mul_of_nonneg_left hKη hm.le).trans
      (mul_le_mul_of_nonneg_right hslope (by linarith only [hη])))
  exact potential_lower_of_gauge hu.1
    (hA.trans (gauge_ge_slope_distance hu.1 hRu (Nat.cast_nonneg n)))
    (gauge_radius_ge_of_distance hu.1 hη hA) hβ

theorem potential_pos_of_coarse_slope (n : ℕ) {β R K m u : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) (hu : u ∈ Ioc 0 (R - K)) :
    0 < ((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2) := by
  have hKη : K ≤ R - u := by linarith only [hu.2]
  have hη : 0 < R - u := by linarith only [hK, hKη]
  have hG : 0 < (n : ℝ) / u - n * u / R ^ 2 :=
    (mul_pos (hm.trans_le hslope) hη).trans_le
      (gauge_ge_slope_distance hu.1 (sub_pos.mp hη) (Nat.cast_nonneg n))
  exact (div_pos (sq_pos_of_pos hG) (by norm_num)).trans_le
    (potential_ge_half_gauge_sq n hβ hm hK hmK hslope hu)

theorem potential_quadratic_lower (n : ℕ) {β R K m u : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) (hu : u ∈ Ioc 0 (R - K)) :
    (m ^ 2 / 8) * (1 + (R - u)) ^ 2 ≤
      ((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2) := by
  have hη : 1 ≤ R - u := by linarith only [hu.2, hK]
  have hG := gauge_ge_slope_distance (R := R) hu.1 (by linarith only [hη]) (Nat.cast_nonneg n)
  have hlinear : m / 2 * (1 + (R - u)) ≤ (n : ℝ) / u - n * u / R ^ 2 := by
    have hs := mul_le_mul_of_nonneg_right hslope (by linarith only [hη] : 0 ≤ R - u)
    have hd := mul_nonneg hm.le (sub_nonneg.mpr hη)
    nlinarith only [hG, hs, hd]
  have hnonneg : 0 ≤ m / 2 * (1 + (R - u)) := by positivity
  have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans hlinear)).mpr hlinear
  have hlower := potential_ge_half_gauge_sq n hβ hm hK hmK hslope hu
  nlinarith only [hsq, hlower]

end GiantVortex.EmptyCore
end
