module

public import GiantVortex.Frozen.ExteriorC2SpaceV1

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorMagneticRaw (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z : ExteriorC2Space β Y) :
    C(Ici (Y : ℝ), ℝ) :=
  let npos : Ioi (0 : ℝ) := ⟨(n : ℝ), Nat.cast_pos.mpr hn⟩
  ⟨fun y => ((R : ℝ) + (y : ℝ)) / (npos : ℝ) * PairedHalfLineC2.fieldG z 0 y,
    by fun_prop⟩

end GiantVortex
end
