module

public import GiantVortex.RadialFrobeniusUniqueness
public import GiantVortex.RadialFrobeniusPositivity
public import GiantVortex.EmptyCorePotentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual empty-core coefficients specialize the constructed Frobenius branch. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.EmptyCore
open RadialFrobenius

theorem potential_specialization (n : ℕ) (R β u : ℝ) (hR : R ≠ 0) (hu : u ≠ 0) :
    ((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 +
        4 * (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) +
        4 * ((n : ℝ) ^ 2 / (4 * R ^ 4)) * u ^ 2 =
      ((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2) := by
  field_simp [hR, hu]
  ring

theorem branch_empty_core_deriv_hasDerivAt (n : ℕ) (R β : ℝ)
    (hR : R ≠ 0) {u : ℝ} (hu : 0 < u) :
    let B := branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)
      ((n : ℝ) ^ 2 / (4 * R ^ 4))
    HasDerivAt (deriv B)
      ((((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2)) * B u) u := by
  dsimp only
  apply (branch_deriv_hasDerivAt n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)
    ((n : ℝ) ^ 2 / (4 * R ^ 4)) hu).congr_deriv
  exact congrArg (fun v => v * branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)
    ((n : ℝ) ^ 2 / (4 * R ^ 4)) u) (potential_specialization n R β u hR hu.ne')

theorem branch_empty_core_positive (n : ℕ) {R β K m : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hKR : K < R) (hslope : m ≤ (n : ℝ) / R ^ 2) :
    let B := branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)
      ((n : ℝ) ^ 2 / (4 * R ^ 4))
    ∀ u ∈ Ioc 0 (R - K), 0 < B u ∧ 0 < deriv B u := by
  apply branch_positive_of_potential_nonneg
  intro u hu
  have hR : R ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hK |>.trans hKR)
  rw [potential_specialization n R β u hR hu.1.ne']
  exact (potential_pos_of_coarse_slope n hβ hm hK hmK hslope hu).le

end GiantVortex.EmptyCore
end
