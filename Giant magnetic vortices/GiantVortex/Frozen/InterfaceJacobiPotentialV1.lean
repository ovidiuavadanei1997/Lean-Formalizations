module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! The zeroth-order matrix in the manuscript's unsymmetrized Jacobi operator. -/

noncomputable section
@[expose] public section
namespace GiantVortex

/-- The literal potential matrix Qβ, so that the source operator is D²-Qβ. -/
def interfaceJacobiPotential (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0) +
        (2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1),
      (4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0) +
        (2 * (interfaceOrbit β).1 y ^ 2) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1)])

end GiantVortex
end
