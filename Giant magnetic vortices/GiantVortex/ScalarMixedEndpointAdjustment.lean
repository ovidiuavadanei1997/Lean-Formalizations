module

public import GiantVortex.ScalarMixedKernelIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact rank-one algebra for a change of the mixed right boundary condition. -/

public section
namespace GiantVortex.ScalarMixedKernelIntegral

/-- Adding a multiple of the left mode to the right mode changes the Green kernel by rank one. -/
theorem kernel_rank_one_difference (d ell : ℝ → ℝ) (ε x s : ℝ) :
    kernel (fun t => d t + ε * ell t) ell x s - kernel d ell x s =
      -ε * ell x * ell s := by
  unfold kernel
  split_ifs
  all_goals ring

/-- The scalar endpoint adjustment has the two exact rank-one parameter identities. -/
theorem endpoint_parameter_identities (d ell σ : ℝ) (h : 1 + σ * d * ell ≠ 0) :
    let ε := -σ * d ^ 2 / (1 + σ * d * ell)
    let r := d + ε * ell
    ε = -σ * d * r ∧ r = d / (1 + σ * d * ell) := by
  dsimp only
  constructor
  all_goals field_simp [h]
  all_goals ring_nf at *
  field_simp [h]
  ring

end GiantVortex.ScalarMixedKernelIntegral
end
