module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Reordering the three-term symbol integral in an abstract scalar context. -/

public section
open MeasureTheory
namespace GiantVortex.RadialTrueOverlap

theorem three_term_integral_reorder {p d dd Φ : ℝ → ℝ} {β L T : ℝ} :
    (∫ η in L..T, |dd η| / (p η) ^ 2 + |d η| ^ 2 / (p η) ^ 3 +
      β * (Φ η) ^ 2 / p η) =
    (∫ η in L..T, β * (Φ η) ^ 2 / p η + (d η) ^ 2 / (p η) ^ 3 +
      |dd η| / (p η) ^ 2) := by
  apply intervalIntegral.integral_congr
  intro η _hη
  simp only [sq_abs]
  ring

end GiantVortex.RadialTrueOverlap
end
