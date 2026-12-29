module

public import GiantVortex.ExteriorWronskianCoefficientExpressions

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex

@[expose] def ExteriorBesselCoefficients (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (A B : ℝ)
    (z : ExteriorC2Space β Y) : Prop :=
  Tendsto (exteriorMagneticWronskianCoefficient n hn R z) atTop (𝓝 A) ∧
    Tendsto (exteriorScalarWronskianCoefficient R z) atTop (𝓝 B)

end GiantVortex
end
