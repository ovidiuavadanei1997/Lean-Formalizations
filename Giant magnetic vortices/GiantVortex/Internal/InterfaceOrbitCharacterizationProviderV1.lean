module

public import GiantVortex.Frozen.InterfaceOrbitV1

/-!
# Complete characterization of the canonical interface orbit

The predicate equivalence characterizes the orbit on its entire valid
carrier. The strict signs and Hamiltonian identity concern that same pair.
They are transferred from the proved joint interface theorem by uniqueness.
No additional existence, regularity, endpoint, or sign premise is supplied.
-/

public section

namespace GiantVortex.Internal

/-- The canonical pair is exactly the classical normalized interface
solution, and has all seven strict signs and the zero Hamiltonian identity. -/
theorem interfaceOrbit_characterization_v1 {β : Set.Ioo (0 : ℝ) 4} :
    (∀ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution β U ↔ U = interfaceOrbit β) ∧
    (∀ y : ℝ,
      0 < (interfaceOrbit β).1 y ∧ (interfaceOrbit β).1 y < 1 ∧
      0 < deriv (interfaceOrbit β).1 y ∧ 0 < (interfaceOrbit β).2 y ∧
      -Real.sqrt (β : ℝ) < deriv (interfaceOrbit β).2 y ∧
      deriv (interfaceOrbit β).2 y < 0 ∧
      0 < deriv (deriv (interfaceOrbit β).2) y) ∧
    (∀ y : ℝ,
      (deriv (interfaceOrbit β).1 y) ^ 2 +
        (1 / 2 : ℝ) * (deriv (interfaceOrbit β).2 y) ^ 2 =
      (interfaceOrbit β).2 y ^ 2 * (interfaceOrbit β).1 y ^ 2 +
        ((β : ℝ) / 2) * (1 - (interfaceOrbit β).1 y ^ 2) ^ 2) := by
  obtain ⟨U, hU, hunique, hsigns, hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hex : ∃! V : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution β V :=
    ⟨U, hU, hunique⟩
  have hOrbit : InterfaceSolution β (interfaceOrbit β) := by
    unfold interfaceOrbit
    exact (Classical.choose_spec hex).1
  have hOrbitU : interfaceOrbit β = U := hunique (interfaceOrbit β) hOrbit
  refine ⟨?_, ?_, ?_⟩
  · intro V
    constructor
    · intro hV
      exact (hunique V hV).trans hOrbitU.symm
    · intro hV
      rw [hV]
      exact hOrbit
  · simpa only [hOrbitU] using hsigns
  · simpa only [hOrbitU] using hH

end GiantVortex.Internal

end
