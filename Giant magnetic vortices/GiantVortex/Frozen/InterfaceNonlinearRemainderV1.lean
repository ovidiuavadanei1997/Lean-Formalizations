module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The exact nonlinear remainder in the boundary difference equation. -/

noncomputable section
@[expose] public section
namespace GiantVortex

/-- The positive quadratic and cubic remainder Qβᶦⁿᵗ in Aβ V = R + Qβᶦⁿᵗ(V). -/
def interfaceNonlinearRemainder (β : Set.Ioo (0 : ℝ) 4) (y : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    2 * (interfaceOrbit β).2 y * z 0 * z 1 + (interfaceOrbit β).1 y * (z 1) ^ 2 +
      z 0 * (z 1) ^ 2 + 3 * (β : ℝ) * (interfaceOrbit β).1 y * (z 0) ^ 2 +
      (β : ℝ) * (z 0) ^ 3,
    2 * (interfaceOrbit β).2 y * (z 0) ^ 2 +
      4 * (interfaceOrbit β).1 y * z 0 * z 1 + 2 * z 1 * (z 0) ^ 2]

end GiantVortex
end
