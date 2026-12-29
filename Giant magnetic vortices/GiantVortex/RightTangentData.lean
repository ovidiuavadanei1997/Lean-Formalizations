module

public import GiantVortex.RightComparisonSum
public import GiantVortex.InterfaceJacobiRawRay

/-! The canonical planar solution, its linearized Cauchy state and the
two scalar terminal coefficients, in the order (magnetic, Higgs defect). -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

@[expose] def atInterface (u : ExteriorC2Space β K) : Prop :=
  ∀ y : Ici (K : ℝ), fieldG u 0 y = (interfaceOrbit β).2 y ∧
    fieldH u 0 y = 1 - (interfaceOrbit β).1 y ∧
    fieldG u 1 y = deriv (interfaceOrbit β).2 y ∧
    fieldH u 1 y = -deriv (interfaceOrbit β).1 y

@[expose] def limits (β : Ioo (0 : ℝ) 4) (g h : ℝ) : Prop :=
  Tendsto (fun y : ℝ => Real.exp (Real.sqrt 2 * y) * (interfaceOrbit β).2 y) atTop (𝓝 g) ∧
  Tendsto (fun y : ℝ => Real.exp (Real.sqrt (2 * (β : ℝ)) * y) *
    (1 - (interfaceOrbit β).1 y)) atTop (𝓝 h)

@[expose] def variationState (w : ExteriorC2Space β K) (y : Ici (K : ℝ)) : Fin 4 → ℝ :=
  ![-fieldH w 0 y, fieldG w 0 y, -fieldH w 1 y, fieldG w 1 y]

@[expose] def linearTail (w : ExteriorC2Space β K) (a : ℝ × ℝ) (ρ : ℝ) (f : Forcing K) : Prop :=
  ∀ y : Ici (K : ℝ),
    row (kernel none (Real.sqrt 2) 1 y) (force K (Real.sqrt 2 + ρ) f.1) y
      (fieldG w 0 y - a.1 * Real.exp (-Real.sqrt 2 * (y : ℝ))) ∧
    row (kernel none (Real.sqrt (2 * (β : ℝ))) 0 y)
      (force K (Real.sqrt (2 * (β : ℝ)) + ρ) f.2) y
      (fieldH w 0 y - a.2 * Real.exp (-Real.sqrt (2 * (β : ℝ)) * (y : ℝ)))

@[expose] def channels (w : ExteriorC2Space β K) (a : ℝ × ℝ) : Prop :=
  Tendsto (fun t : ℝ => Real.exp (Real.sqrt 2 * t) * fieldG w 0 (projIci (K:ℝ) t))
    atTop (𝓝 a.1) ∧
  Tendsto (fun t : ℝ => Real.exp (Real.sqrt (2 * (β : ℝ)) * t) *
    fieldH w 0 (projIci (K:ℝ) t)) atTop (𝓝 a.2)

end GiantVortex.RightTail
end
