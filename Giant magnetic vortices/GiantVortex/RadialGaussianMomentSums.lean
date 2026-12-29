module

public import GiantVortex.RadialGaussianTailBounds
import Mathlib.Tactic.Linarith

/-! A uniform Gaussian envelope for the two finite sums of Volterra moments. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem exists_gaussian_moment_sum_bound (j k : ℕ) {A B D c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 < D) (hc : 0 < c) :
    ∃ K > 0, ∀ η : ℝ, 1 ≤ η →
      D * Real.exp (-(c / 2) * η ^ 2) +
        A * (∫ t in Ici η, t ^ j * Real.exp (-c * t ^ 2)) +
        B * (∫ t in Ici η, t ^ k * Real.exp (-c * t ^ 2)) ≤
          K * Real.exp (-(c / 2) * η ^ 2) := by
  let Tj := ∫ t in Ici (1 : ℝ), t ^ j * Real.exp (-(c / 2) * t ^ 2)
  let Tk := ∫ t in Ici (1 : ℝ), t ^ k * Real.exp (-(c / 2) * t ^ 2)
  have hTj : 0 ≤ Tj := gaussian_moment_nonneg j (c / 2) zero_le_one
  have hTk : 0 ≤ Tk := gaussian_moment_nonneg k (c / 2) zero_le_one
  refine ⟨D + A * Tj + B * Tk,
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hD (mul_nonneg hA hTj)) (mul_nonneg hB hTk), ?_⟩
  intro η hη
  have hj := mul_le_mul_of_nonneg_left (gaussian_moment_tail_le j hc hη) hA
  have hk := mul_le_mul_of_nonneg_left (gaussian_moment_tail_le k hc hη) hB
  change A * _ ≤ A * (Tj * _) at hj
  change B * _ ≤ B * (Tk * _) at hk
  nlinarith only [hj, hk]

end GiantVortex.RadialCore
end
