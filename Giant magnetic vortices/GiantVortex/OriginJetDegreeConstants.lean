module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Uniform polynomial constants for the first two origin derivative estimates. -/

public section
namespace GiantVortex.RadialOrigin

theorem origin_jet_degree_constants_le {N σ β : ℝ}
    (hN : 6 ≤ N) (hσ : 2 ≤ σ) (hNσ : N / 6 ≤ σ) (hβ : β ≤ 4) :
    (N ^ 2 + β) / σ ≤ 12 * N ∧
      N ^ 2 + β + (N ^ 2 + β) / σ ≤ 4 * N ^ 2 := by
  have hK : N ^ 2 + β ≤ 2 * N ^ 2 := by nlinarith only [hβ, hN, sq_nonneg (N - 6)]
  have hD : (N ^ 2 + β) / σ ≤ 12 * N :=
    (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hσ)).mpr
      (by nlinarith only [hK,
        (mul_le_mul_of_nonneg_left hNσ (show 0 ≤ 12 * N by linarith only [hN]))])
  exact ⟨hD, by nlinarith only [hK, hD, hN, sq_nonneg (N - 6)]⟩

end GiantVortex.RadialOrigin
end
