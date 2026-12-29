module

public import GiantVortex.InterfaceExistence
public import GiantVortex.InterfaceUniqueness

public section

open Filter
open scoped Topology

namespace GiantVortex.Internal

theorem interface_exists_unique_v1 {β : Set.Ioo (0 : ℝ) 4} :
    ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution β U ∧
      (∀ V : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution β V → V = U) ∧
      (∀ y : ℝ,
        0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧
        0 < U.2 y ∧ -Real.sqrt (β : ℝ) < deriv U.2 y ∧ deriv U.2 y < 0 ∧
        0 < deriv (deriv U.2) y) ∧
      (∀ y : ℝ,
        (deriv U.1 y) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 y) ^ 2 =
          U.2 y ^ 2 * U.1 y ^ 2 + ((β : ℝ) / 2) * (1 - U.1 y ^ 2) ^ 2) := by
  obtain ⟨U, hU, hs, hH⟩ := exists_interface_solution_with_signs
    (β : ℝ) β.property.1 β.property.2
  exact ⟨U, hU, fun V hV => interface_solution_unique β V U hV hU, hs, hH⟩

end GiantVortex.Internal

end
