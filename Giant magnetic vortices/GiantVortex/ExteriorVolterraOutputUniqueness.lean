module

public import GiantVortex.ExteriorVolterraRelation
import GiantVortex.PairedHalfLineC2Construction

/-! Extensionality of exterior fields and uniqueness of the output specified
by the literal Volterra graph. No existence or contraction is asserted. -/

public section
open Set
namespace GiantVortex

theorem exteriorC2Space_ext {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    {z w : ExteriorC2Space β Y}
    (hG : ∀ y, PairedHalfLineC2.fieldG z 0 y = PairedHalfLineC2.fieldG w 0 y)
    (hH : ∀ y, PairedHalfLineC2.fieldH z 0 y = PairedHalfLineC2.fieldH w 0 y) :
    z = w := by
  exact PairedHalfLineC2.ext_value
    (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne')
    (fun y => (PairedHalfLineC2.expWeight_pos _ _ y).ne')
    (ContinuousMap.ext hG) (ContinuousMap.ext hH)

theorem exteriorVolterraRelation_unique_output (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    {A B : ℝ} {z w w' : ExteriorC2Space β Y}
    (h : ExteriorVolterraRelation n hn R A B z w)
    (h' : ExteriorVolterraRelation n hn R A B z w') : w = w' := by
  apply exteriorC2Space_ext
  · exact fun y => (exteriorMagneticRaw_normalized n hn R w y).symm.trans
      ((congrArg (fun t : ℝ => (n : ℝ) / ((R : ℝ) + (y : ℝ)) * t)
        ((h y).2.2.1.trans (h' y).2.2.1.symm)).trans
          (exteriorMagneticRaw_normalized n hn R w' y))
  · exact fun y => (h y).2.2.2.trans (h' y).2.2.2.symm

end GiantVortex
end
