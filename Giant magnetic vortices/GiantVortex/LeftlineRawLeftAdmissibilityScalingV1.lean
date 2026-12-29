module

public import GiantVortex.InterfaceJacobiBasics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Actual left admissibility and all actual Cauchy coordinates scale by
every real amplitude, including zero. The normalizer is not differentiated. -/

public section

open Filter
open scoped Topology

namespace GiantVortex.LeftlineRawLeftAdmissibilityScalingV1

/-- Scalar multiplication preserves an actual global admissible solution,
its finite scalar ratio, both magnetic zero traces, and the full Cauchy state. -/
theorem actual_left_admissibility_smul
    {β : Set.Ioo (0 : ℝ) 4} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : InterfaceJacobiSolution β U) (M : ℝ → ℝ) (A a : ℝ)
    (hξ : Tendsto (fun y => U.1 y / M y) atBot (𝓝 A))
    (hψ : Tendsto U.2 atBot (𝓝 0))
    (hψp : Tendsto (deriv U.2) atBot (𝓝 0)) :
    InterfaceJacobiSolution β (a • U) ∧
      Tendsto (fun y => (a • U).1 y / M y) atBot (𝓝 (a * A)) ∧
      Tendsto (a • U).2 atBot (𝓝 0) ∧
      Tendsto (deriv (a • U).2) atBot (𝓝 0) ∧
      ∀ y : ℝ,
        (![ (a • U).1 y, (a • U).2 y,
          deriv (a • U).1 y, deriv (a • U).2 y] : Fin 4 → ℝ) =
          a • (![U.1 y, U.2 y, deriv U.1 y, deriv U.2 y] : Fin 4 → ℝ) := by
  have hd1 : deriv (a • U).1 = a • deriv U.1 := by
    funext y
    exact deriv_const_smul a (hU.1.differentiable (by decide) y)
  have hd2 : deriv (a • U).2 = a • deriv U.2 := by
    funext y
    exact deriv_const_smul a (hU.2.1.differentiable (by decide) y)
  refine ⟨InterfaceJacobiBasics.jacobi_smul hU a, ?_, ?_, ?_, ?_⟩
  · have h := hξ.const_mul a
    apply h.congr
    intro y
    change a * (U.1 y / M y) = (a * U.1 y) / M y
    ring
  · change Tendsto (fun y => a * U.2 y) atBot (𝓝 0)
    simpa only [mul_zero] using hψ.const_mul a
  · rw [hd2]
    change Tendsto (fun y => a * deriv U.2 y) atBot (𝓝 0)
    simpa only [mul_zero] using hψp.const_mul a
  · intro y
    rw [hd1, hd2]
    ext i
    fin_cases i <;> rfl

end GiantVortex.LeftlineRawLeftAdmissibilityScalingV1

end
