module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1

public section

namespace GiantVortex

/-- The literal classical interface Jacobi equations, with no boundedness,
endpoint, normalization, decay or constructed-family condition added. -/
@[expose] def InterfaceJacobiSolution
    (β : Set.Ioo (0 : ℝ) 4)
    (U : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  ContDiff ℝ 2 U.1 ∧
  ContDiff ℝ 2 U.2 ∧
  (∀ y : ℝ,
    deriv (deriv U.1) y =
      ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) *
          U.1 y +
        2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.2 y) ∧
  (∀ y : ℝ,
    deriv (deriv U.2) y =
      4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.1 y +
        2 * (interfaceOrbit β).1 y ^ 2 * U.2 y)

end GiantVortex

end
