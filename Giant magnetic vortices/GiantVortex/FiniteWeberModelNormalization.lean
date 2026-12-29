module

public import GiantVortex.FiniteWeberModels

/-! Function equalities between the generic signed model and the literal
recessive and growing normalizations, including use under within derivatives. -/

public section
open MeasureTheory
namespace GiantVortex.FiniteWeber

theorem recessive_model_eq (p : ℝ → ℝ) (L : ℝ) :
    model p L (-1) 1 =
      (fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-(∫ s in L..η, p s))) := by
  funext η
  simp only [model, action, one_mul, neg_one_mul]

theorem growing_model_eq (p : ℝ → ℝ) (L : ℝ) :
    model p L 1 (1 / 2) =
      (fun η => (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (∫ s in L..η, p s)) := by
  funext η
  simp only [model, action, one_mul]

end GiantVortex.FiniteWeber
end
