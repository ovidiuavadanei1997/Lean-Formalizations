module

public import GiantVortex.InterfaceNonlinearRemainder
public import GiantVortex.InterfaceJacobiPotential

/-! Exact polynomial expansion around the canonical interface, with the manuscript's signs. -/

public section
namespace GiantVortex.InterfaceRemainder
local notation "P" => Set.Ioo (0 : ℝ) 4
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For any perturbation value z and second derivative a, F(background + perturbation)
is the unsymmetrized Jacobi expression minus the positive nonlinear remainder.
The background equations are supplied by the canonical orbit characterization. -/
theorem interface_expansion (β : P) (y : ℝ) (z a : E) :
    WithLp.toLp 2 ![
      deriv (deriv (interfaceOrbit β).1) y + a 0 -
        ((interfaceOrbit β).2 y + z 1) ^ 2 * ((interfaceOrbit β).1 y + z 0) -
        (β : ℝ) * ((interfaceOrbit β).1 y + z 0) * (((interfaceOrbit β).1 y + z 0) ^ 2 - 1),
      deriv (deriv (interfaceOrbit β).2) y + a 1 -
        2 * ((interfaceOrbit β).2 y + z 1) * ((interfaceOrbit β).1 y + z 0) ^ 2] =
      a - interfaceJacobiPotential β y z - interfaceNonlinearRemainder β y z := by
  have hs : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  rw [hs.2.2.1 y, hs.2.2.2.1 y, InterfacePotential.potential_apply]
  ext i
  fin_cases i <;> dsimp [interfaceNonlinearRemainder] <;> ring

end GiantVortex.InterfaceRemainder
end
