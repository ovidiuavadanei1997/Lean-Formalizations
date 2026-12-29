module

public import GiantVortex.EmptyCoreEndpointAsymptotics
public import GiantVortex.ScaledSingularLimit
import Mathlib.Tactic.Ring

/-! The Riccati error is positive near the origin, as a consequence of both endpoint expansions. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem scaled_log_error_tendsto (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    Tendsto (fun u : ℝ => u * (deriv (branch n a b) u / branch n a b u -
      Real.sqrt (((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2)))
      (𝓝[>] 0) (𝓝 ((n : ℝ) + 1 / 2 - Real.sqrt ((n : ℝ) ^ 2 - 1 / 4))) := by
  have hlog := ScaledSingularLimit.tendsto_of_correction (branch_log_deriv_correction_limit n a b)
  have hπ := ScaledSingularLimit.tendsto_of_correction
    (SingularSqrt.correction_tendsto (EmptyCore.indicial_square_pos n hn) (4 * a) (4 * b))
  convert hlog.sub hπ using 1
  funext u
  ring

theorem log_error_eventually_pos (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      0 < deriv (branch n a b) u / branch n a b u -
        Real.sqrt (((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2) :=
  ScaledSingularLimit.eventually_pos_of_scaled_tendsto (EmptyCore.indicial_gap_pos n hn)
    (scaled_log_error_tendsto n hn a b)

end GiantVortex.RadialFrobenius
end
