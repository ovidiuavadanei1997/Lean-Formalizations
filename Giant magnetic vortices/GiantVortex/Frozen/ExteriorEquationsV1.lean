module

public import GiantVortex.Frozen.ExteriorC2SpaceV1

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def ExteriorEquations (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z : ExteriorC2Space β Y) : Prop :=
  ∀ y : Ici (Y : ℝ),
    let u : ℝ := (R : ℝ) + (y : ℝ)
    let G : Fin 3 → ℝ := fun j => PairedHalfLineC2.fieldG z j y
    let H : Fin 3 → ℝ := fun j => PairedHalfLineC2.fieldH z j y
    (G 2 + G 1 / u - (2 + 1 / u ^ 2) * G 0 =
      -4 * G 0 * H 0 + 2 * G 0 * (H 0) ^ 2) ∧
    (H 2 + H 1 / u - 2 * (β : ℝ) * H 0 =
      -((G 0) ^ 2 - (G 0) ^ 2 * H 0 +
        3 * (β : ℝ) * (H 0) ^ 2 - (β : ℝ) * (H 0) ^ 3))

end GiantVortex
end
