module

public import GiantVortex.PrivateGaussianLiteralDominant
import Mathlib.Tactic.Ring

/-! The exact Weber exponents and a uniform literal-companion coefficient. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateGaussianLiteralDominant

/-- The coefficient 2+41E+4ν is fixed before c,u,x0 and all eventual onsets. -/
theorem literal_weber_dominant_error_bound (ν E : ℝ) (hν : 0 < ν) (hE : 0 ≤ E) :
    ∀ c : ℝ, c < 0 → ∀ u : ℝ → ℝ,
      ContinuousOn u (Iic c) →
      (∀ x ∈ Iic c, 0 < u x) →
      (∀ᶠ r : ℝ in atTop,
        |u (-r) / (r ^ ((ν - 1) / 2) * exp (-(r ^ 2) / 4)) - 1| ≤ E / r ^ 2) →
      ∀ x0 : ℝ, x0 ≤ c →
      ∀ᶠ r : ℝ in atTop,
        |(u (-r) * ∫ s in x0..-r, (u s)⁻¹ ^ 2) /
          (-r ^ (-((ν + 1) / 2)) * exp (r ^ 2 / 4)) - 1| ≤
          (2 + 41 * E + 4 * ν) / r ^ 2 := by
  have hA : 2 * ((ν - 1) / 2) + 1 = ν := by ring
  have hB : -((ν - 1) / 2) - 1 = -((ν + 1) / 2) := by ring
  simpa only [recessiveScale, dominantScale, hA, hB, abs_of_pos hν, neg_mul] using
    literal_dominant_error_bound ((ν - 1) / 2) E hE

end GiantVortex.PrivateGaussianLiteralDominant

end
