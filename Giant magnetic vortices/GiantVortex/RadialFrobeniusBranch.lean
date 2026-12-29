module

public import GiantVortex.RadialFrobeniusRegularity
public import GiantVortex.PowerSquaredComposition
import GiantVortex.RadialFrobeniusEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The coefficient-one regular radial branch, before normalization at the window endpoint. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

@[expose] noncomputable def branch (n : ℕ) (a b : ℝ) : ℝ → ℝ :=
  PowerSquaredComposition.value ((n : ℝ) + 1 / 2) (regularFactor n a b)

theorem branch_contDiffOn (n : ℕ) (a b : ℝ) :
    ContDiffOn ℝ ⊤ (branch n a b) (Ioi 0) := by
  intro u hu
  exact ((contDiffAt_id.rpow_const_of_ne hu.ne').mul
    ((regularFactor_contDiff n a b).contDiffAt.comp u
      (contDiffAt_id.pow 2))).contDiffWithinAt

theorem branch_equation (n : ℕ) (a b u : ℝ) (hu : 0 < u) :
    deriv (deriv (branch n a b)) u =
      (((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2) * branch n a b u := by
  change deriv (deriv (PowerSquaredComposition.value _ _)) u = _
  rw [PowerSquaredComposition.second_deriv_value hu
    (fun v => (regularFactor_hasDerivAt n a b v).differentiableAt)
    (regularFactor_deriv_hasDerivAt n a b (u ^ 2)).differentiableAt]
  have heq := regularFactor_equation n a b (u ^ 2)
  have hpoly :
      (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 2 - 1) * regularFactor n a b (u ^ 2) +
          2 * (2 * ((n : ℝ) + 1 / 2) + 1) * u ^ 2 *
            deriv (regularFactor n a b) (u ^ 2) +
        4 * u ^ 4 * deriv (deriv (regularFactor n a b)) (u ^ 2)) =
      (((n : ℝ) ^ 2 - 1 / 4) + 4 * u ^ 2 * (a + b * u ^ 2)) *
        regularFactor n a b (u ^ 2) := by
    calc
      _ = ((n : ℝ) ^ 2 - 1 / 4) * regularFactor n a b (u ^ 2) + 4 * u ^ 2 *
        (u ^ 2 * deriv (deriv (regularFactor n a b)) (u ^ 2) +
          ((n : ℝ) + 1) * deriv (regularFactor n a b) (u ^ 2)) := by ring
      _ = _ := by rw [heq]; ring
  rw [hpoly, Real.rpow_sub hu, Real.rpow_two]
  change _ = _ * (u ^ ((n : ℝ) + 1 / 2) * regularFactor n a b (u ^ 2))
  field_simp [hu.ne']
  ring

end GiantVortex.RadialFrobenius
end
