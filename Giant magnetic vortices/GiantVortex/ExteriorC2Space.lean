module

public import GiantVortex.PairedHalfLineC2Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import GiantVortex.Frozen.ExteriorC2SpaceV1
public import GiantVortex.Frozen.ExteriorMagneticRawV1
public import GiantVortex.ExteriorRadialCoordinate
import Mathlib.Tactic.FieldSimp

noncomputable section
public section
open Set
namespace GiantVortex

theorem exteriorC2Space_norm_eq (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ))
    (z : ExteriorC2Space β Y) :
    ‖z‖ = ∑ j : Fin 3, ⨆ y : Ici (Y : ℝ),
      (Real.exp (Real.sqrt 2 * (y : ℝ)) * |PairedHalfLineC2.fieldG z j y| +
        Real.exp (Real.sqrt (2 * (β : ℝ)) * (y : ℝ)) * |PairedHalfLineC2.fieldH z j y|) :=
  PairedHalfLineC2.norm_eq_exponential z

theorem exteriorMagneticRaw_normalized (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z : ExteriorC2Space β Y)
    (y : Ici (Y : ℝ)) :
    (n : ℝ) / ((R : ℝ) + (y : ℝ)) * exteriorMagneticRaw n hn R z y =
      PairedHalfLineC2.fieldG z 0 y := by
  change (n : ℝ) / ((R : ℝ) + (y : ℝ)) *
    (((R : ℝ) + (y : ℝ)) / (n : ℝ) * PairedHalfLineC2.fieldG z 0 y) = _
  field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne',
    (add_pos R.property (Y.property.trans_le y.property)).ne']

end GiantVortex
end
