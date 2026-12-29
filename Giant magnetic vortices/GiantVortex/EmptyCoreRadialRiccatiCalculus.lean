module

public import GiantVortex.EmptyCoreRiccatiEndpointData
public import GiantVortex.EmptyCoreSymbolRatio
public import GiantVortex.ScalarRadialRiccatiCalculus

/-! Actual radial Riccati jets and the symbol ratio on the same full core. -/

public section
open Set
namespace GiantVortex.EmptyCore
open RadialFrobenius

theorem radial_error_hasDerivAt (n : ℕ) (R β : ℝ) (hR : R ≠ 0) {u : ℝ} (hu : 0 < u)
    (hV : 0 < ((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2))
    (hB : branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4)) u ≠ 0) :
    let B := branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))
    let π := fun t : ℝ => Real.sqrt (((n : ℝ) / t - n * t / R ^ 2) ^ 2 - β - 1 / (4 * t ^ 2))
    let ρ := fun t : ℝ => deriv B t / B t - π t
    HasDerivAt ρ (-2 * π u * ρ u - ρ u ^ 2 - deriv π u) u := by
  dsimp only
  exact ScalarRiccati.radial_error_equation
    (branch_hasDerivAt n _ _ hu) (branch_empty_core_deriv_hasDerivAt n R β hR hu) hB
    (radial_symbol_hasDerivAt n R β hu hV).differentiableAt.hasDerivAt (Real.sq_sqrt hV.le)

theorem radial_symbol_sign_ratio (n : ℕ) (hn : 1 ≤ n) {β R K m u : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) (hu : u ∈ Ioc 0 (R - K)) :
    let π := fun t : ℝ => Real.sqrt (((n : ℝ) / t - n * t / R ^ 2) ^ 2 - β - 1 / (4 * t ^ 2))
    0 < -deriv π u ∧ (-deriv π u) / π u ^ 2 ≤ (16 / m) / (1 + (R - u)) ^ 2 := by
  dsimp only
  have hV := potential_pos_of_coarse_slope n hβ hm hK hmK hslope hu
  rw [(radial_symbol_hasDerivAt n R β hu.1 hV).deriv]
  simp only [neg_div, neg_neg]
  exact symbol_jet_ratio n hn hβ hm hK hmK hslope hu

end GiantVortex.EmptyCore
end
