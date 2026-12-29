module

public import GiantVortex.ModifiedBesselIntegralI
public import GiantVortex.ModifiedBesselIntegralK

/-! Literal positive-rate Bessel modes for the two radial linear equations.
Both the rate and radial variable have their genuine positive carriers. -/

noncomputable section
public section
open Set
namespace GiantVortex.ModifiedBessel

/-- Decaying order-zero radial mode. -/
@[expose] def k0 (q u : Ioi (0 : ℝ)) : ℝ :=
  K 0 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩

/-- Growing order-zero radial mode. -/
@[expose] def i0 (q u : Ioi (0 : ℝ)) : ℝ :=
  I 0 ((q : ℝ) * (u : ℝ))

/-- Decaying magnetic mode, including the radial prefactor. -/
@[expose] def k1 (q u : Ioi (0 : ℝ)) : ℝ :=
  (u : ℝ) * K 1 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩

/-- Growing magnetic mode, including the radial prefactor. -/
@[expose] def i1 (q u : Ioi (0 : ℝ)) : ℝ :=
  (u : ℝ) * I 1 ((q : ℝ) * (u : ℝ))

end GiantVortex.ModifiedBessel
end
