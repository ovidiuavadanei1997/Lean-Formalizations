module

public import GiantVortex.EmptyCoreRadialRiccatiCalculus
public import GiantVortex.ScalarFirstCrossing
public import GiantVortex.RadialRiccatiWeightedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The stronger Riccati error estimate at a physical left endpoint, from coarse scalar data. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.EmptyCore
open RadialFrobenius

theorem radial_error_bound_at_left (n : ℕ) (hn : 1 ≤ n) {β R K m : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hKR : K < R) (hslope : m ≤ (n : ℝ) / R ^ 2)
    (hsmall : (16 / m) / (1 + K) ^ 2 < 2) :
    let B := branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))
    let π := fun t : ℝ => Real.sqrt (((n : ℝ) / t - n * t / R ^ 2) ^ 2 - β - 1 / (4 * t ^ 2))
    let ρ := fun t : ℝ => deriv B t / B t - π t
    let δ := (16 / m) / (1 + K) ^ 2
    0 ≤ ρ (R - K) ∧ ρ (R - K) ≤ (δ / (2 - δ)) * π (R - K) := by
  let B := branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))
  let π := fun t : ℝ => Real.sqrt (((n : ℝ) / t - n * t / R ^ 2) ^ 2 - β - 1 / (4 * t ^ 2))
  let ρ := fun t : ℝ => deriv B t / B t - π t
  let δ := (16 / m) / (1 + K) ^ 2
  change 0 ≤ ρ (R - K) ∧ ρ (R - K) ≤ (δ / (2 - δ)) * π (R - K)
  have hR : R ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hK |>.trans hKR)
  have hL : 0 < R - K := sub_pos.mpr hKR
  have hV := fun u (hu : u ∈ Ioc 0 (R - K)) =>
    potential_pos_of_coarse_slope n hβ hm hK hmK hslope hu
  have hB := branch_empty_core_positive n hβ hm hK hmK hKR hslope
  have hdπ : ∀ u ∈ Ioc 0 (R - K), HasDerivAt π (deriv π u) u := fun u hu =>
    (radial_symbol_hasDerivAt n R β hu.1 (hV u hu)).differentiableAt.hasDerivAt
  have hdρ : ∀ u ∈ Ioc 0 (R - K),
      HasDerivAt ρ (-2 * π u * ρ u - ρ u ^ 2 - deriv π u) u := fun u hu =>
    radial_error_hasDerivAt n R β hR hu.1 (hV u hu) (hB u hu).1.ne'
  have hscaleπ := radial_symbol_scaled_limit n hn R β hR
  have hscaleρ := radial_error_scaled_limit n hn R β hR
  constructor
  · apply ScalarFirstCrossing.nonneg_of_positive_derivative_at_zeros hdρ
      (ScaledSingularLimit.eventually_pos_of_scaled_tendsto (indicial_gap_pos n hn) hscaleρ)
      _ (R - K) ⟨hL, le_rfl⟩
    intro u hu hz
    simpa only [hz, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, zero_sub] using
      (radial_symbol_sign_ratio n hn hβ hm hK hmK hslope hu).1
  · apply RadialRiccati.error_upper_bound (radial_symbol_continuousOn n R β hR) hL
      (indicial_sqrt_gt_half n hn) (by positivity : 0 ≤ δ) hsmall hdπ hdρ _ hscaleπ hscaleρ
    intro u hu
    have hratio := (radial_symbol_sign_ratio n hn hβ hm hK hmK hslope hu).2
    have hη : K ≤ R - u := by linarith only [hu.2]
    have hKpos : 0 < 1 + K := by linarith only [hK]
    have hsq : (1 + K) ^ 2 ≤ (1 + (R - u)) ^ 2 :=
      pow_le_pow_left₀ hKpos.le (by linarith only [hη]) 2
    have hcomp := div_le_div_of_nonneg_left (by positivity : 0 ≤ 16 / m)
      (sq_pos_of_pos hKpos) hsq
    exact (div_le_iff₀ (sq_pos_of_pos (Real.sqrt_pos.mpr (hV u hu)))).mp (hratio.trans hcomp)

end GiantVortex.EmptyCore
end
