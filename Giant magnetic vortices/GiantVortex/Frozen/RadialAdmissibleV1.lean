module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

/-- The source admissible class, in its continuous local absolutely continuous
presentation. Actual derivatives represent the weak derivatives; no radial
equation, strict sign, radius or uniform estimate is part of admissibility. -/
def RadialAdmissible (n : ℕ) (β : ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContinuousOn U.1 (Ioi 0) ∧ ContinuousOn U.2 (Ioi 0) ∧
  (∀ A B : ℝ, 0 < A → A ≤ B →
    AbsolutelyContinuousOnInterval U.1 A B ∧ AbsolutelyContinuousOnInterval U.2 A B ∧
    MemLp U.1 2 (volume.restrict (Icc A B)) ∧
    MemLp (deriv U.1) 2 (volume.restrict (Icc A B)) ∧
    MemLp U.2 2 (volume.restrict (Icc A B)) ∧
    MemLp (deriv U.2) 2 (volume.restrict (Icc A B))) ∧
  (∀ r : ℝ, 0 < r → 0 ≤ U.1 r ∧ 0 ≤ U.2 r) ∧
  Tendsto U.1 (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
  Tendsto U.2 (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
  Tendsto U.1 atTop (𝓝 1) ∧ Tendsto U.2 atTop (𝓝 0) ∧
  IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * (deriv U.2 r) ^ 2) (Ioi 0) ∧
  IntegrableOn (fun r : ℝ => r * (deriv U.1 r) ^ 2) (Ioi 0) ∧
  IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / r * (U.2 r) ^ 2 * (U.1 r) ^ 2) (Ioi 0) ∧
  IntegrableOn (fun r : ℝ => β / 2 * r * (1 - (U.1 r) ^ 2) ^ 2) (Ioi 0)

end GiantVortex
end
