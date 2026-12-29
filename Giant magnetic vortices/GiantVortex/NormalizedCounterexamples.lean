module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-! The normalization step in a coercivity proof by contradiction. -/

noncomputable section
public section
namespace GiantVortex.Coercivity
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Failure of a homogeneous estimate produces a unit sequence with residual tending to zero. -/
theorem exists_unit_countersequence (r : P → E → ℝ)
    (hnonneg : ∀ p u, 0 ≤ r p u)
    (hsmul : ∀ p (c : ℝ), 0 < c → ∀ u, r p (c • u) = c * r p u)
    (hfail : ¬∃ C : ℝ, 0 < C ∧ ∀ p u, ‖u‖ ≤ C * r p u) :
    ∃ p : ℕ → P, ∃ u : ℕ → E, ∀ n, ‖u n‖ = 1 ∧ r (p n) (u n) < 1 / ((n : ℝ) + 1) := by
  push Not at hfail
  choose p v hbad using fun n : ℕ => hfail ((n : ℝ) + 1) (by positivity)
  have hn (n : ℕ) : 0 < ‖v n‖ :=
    (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (hnonneg (p n) (v n))).trans_lt (hbad n)
  refine ⟨p, fun n => ‖v n‖⁻¹ • v n, fun n => ⟨?_, ?_⟩⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hn n).ne']
  · rw [hsmul _ _ (inv_pos.mpr (hn n)), inv_mul_eq_div]
    exact (div_lt_div_iff₀ (hn n) (by positivity : 0 < (n : ℝ) + 1)).mpr
      (by simpa only [one_mul, mul_one, mul_comm] using hbad n)

end GiantVortex.Coercivity
end
