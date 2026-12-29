module

public import GiantVortex.EmptyCoreFrobenius
public import GiantVortex.SingularSqrtAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Endpoint exponents and the square-root expansion for the actual empty-core potential. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.EmptyCore

theorem indicial_square_pos (n : ℕ) (hn : 1 ≤ n) : 0 < (n : ℝ) ^ 2 - 1 / 4 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [h, sq_nonneg ((n : ℝ) - 1)]

theorem indicial_sqrt_gt_half (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / 2 < Real.sqrt ((n : ℝ) ^ 2 - 1 / 4) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (Real.lt_sqrt (by norm_num)).mpr
  nlinarith only [h, sq_nonneg ((n : ℝ) - 1)]

theorem indicial_gap_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < (n : ℝ) + 1 / 2 - Real.sqrt ((n : ℝ) ^ 2 - 1 / 4) := by
  have hs := Real.sq_sqrt (indicial_square_pos n hn).le
  have hp : 0 < (n : ℝ) + 1 / 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith only [hs, hp, hn0, Real.sqrt_nonneg ((n : ℝ) ^ 2 - 1 / 4)]

theorem empty_core_symbol_correction_isBigO (n : ℕ) (hn : 1 ≤ n) (R β : ℝ) (hR : R ≠ 0) :
    (fun u : ℝ => Real.sqrt (((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2)) -
      Real.sqrt ((n : ℝ) ^ 2 - 1 / 4) / u) =O[𝓝[>] 0] (fun u => u) := by
  have h := SingularSqrt.correction_isBigO (indicial_square_pos n hn)
    (4 * (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)) (4 * ((n : ℝ) ^ 2 / (4 * R ^ 4)))
  apply h.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [potential_specialization n R β u hR hu.ne']

end GiantVortex.EmptyCore
end
