module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
@[expose] public section
open Set MeasureTheory
namespace GiantVortex

/-- The literal dimensionless radial tension. Physical comparisons use
admissible profiles, so all four terms are integrable. -/
def radialEnergy (n : ℕ) (β : ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    (n : ℝ) ^ 2 / (2 * r) * (deriv U.2 r) ^ 2 + r * (deriv U.1 r) ^ 2 +
    (n : ℝ) ^ 2 / r * (U.2 r) ^ 2 * (U.1 r) ^ 2 +
    β / 2 * r * (1 - (U.1 r) ^ 2) ^ 2

end GiantVortex
end
