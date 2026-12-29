module

public import GiantVortex.ExteriorVolterraIntegrands
public import GiantVortex.Frozen.ExteriorMagneticDecayV1
public import GiantVortex.Frozen.ExteriorScalarDecayV1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex

@[expose] def ExteriorVolterraRelation (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (A B : ℝ)
    (z w : ExteriorC2Space β Y) : Prop :=
  let μ : Measure (Ici (Y : ℝ)) := Measure.comap (fun y : Ici (Y : ℝ) => (y : ℝ)) volume
  ∀ y : Ici (Y : ℝ),
    Integrable (exteriorMagneticIntegrand n hn R z y) μ ∧
    Integrable (exteriorScalarIntegrand n hn R z y) μ ∧
    exteriorMagneticRaw n hn R w y =
      A * exteriorMagneticDecay (exteriorRadialCoordinate R Y y) +
        ∫ s : Ici (Y : ℝ), exteriorMagneticIntegrand n hn R z y s ∂μ ∧
    PairedHalfLineC2.fieldH w 0 y =
      B * exteriorScalarDecay β (exteriorRadialCoordinate R Y y) -
        ∫ s : Ici (Y : ℝ), exteriorScalarIntegrand n hn R z y s ∂μ

end GiantVortex
end
