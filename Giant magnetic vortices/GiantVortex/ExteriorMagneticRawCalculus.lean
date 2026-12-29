module

public import GiantVortex.ExteriorC2Space
public import GiantVortex.RadialMagneticNormalization

/-! Actual closed-ray derivatives of the raw magnetic field reconstructed
from an exterior C² jet. No ordinary derivative of the clamp at the cutoff
is asserted. -/

public section
open Set
namespace GiantVortex

theorem hasDerivWithinAt_exteriorMagneticRaw (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    HasDerivWithinAt (HalfLineC1.extend (exteriorMagneticRaw n hn R z))
      ((PairedHalfLineC2.fieldG z 0 y +
        ((R : ℝ) + (y : ℝ)) * PairedHalfLineC2.fieldG z 1 y) / (n : ℝ))
      (Ici (Y : ℝ)) (y : ℝ) := by
  have hG : HasDerivWithinAt (HalfLineC1.extend (PairedHalfLineC2.fieldG z 0))
      (HalfLineC1.extend (PairedHalfLineC2.fieldG z 1) (y : ℝ))
      (Ici (Y : ℝ)) (y : ℝ) := by
    simpa only [HalfLineC1.extend_coe, show (0 : Fin 2).castSucc = 0 from rfl,
      show (0 : Fin 2).succ = 1 from rfl] using
      PairedHalfLineC2.hasDerivWithinAt_fieldG z (0 : Fin 2) y
  have h := RadialMagneticNormalization.hasDerivWithinAt_inverse_shifted
    (n := (n : ℝ)) (R := (R : ℝ)) hG
  simp only [HalfLineC1.extend_coe] at h
  refine h.congr_of_mem (fun t ht => ?_) y.property
  rw [HalfLineC1.extend_coe _ ⟨t, ht⟩, HalfLineC1.extend_coe _ ⟨t, ht⟩]
  exact div_mul_eq_mul_div _ _ _

theorem derivWithin_exteriorMagneticRaw (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    derivWithin (HalfLineC1.extend (exteriorMagneticRaw n hn R z)) (Ici (Y : ℝ)) (y : ℝ) =
      (PairedHalfLineC2.fieldG z 0 y +
        ((R : ℝ) + (y : ℝ)) * PairedHalfLineC2.fieldG z 1 y) / (n : ℝ) := by
  exact (hasDerivWithinAt_exteriorMagneticRaw n hn R z y).derivWithin
    (uniqueDiffOn_Ici (Y : ℝ) (y : ℝ) y.property)

theorem hasDerivWithinAt_derivWithin_exteriorMagneticRaw (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    HasDerivWithinAt
      (derivWithin (HalfLineC1.extend (exteriorMagneticRaw n hn R z)) (Ici (Y : ℝ)))
      ((2 * PairedHalfLineC2.fieldG z 1 y +
        ((R : ℝ) + (y : ℝ)) * PairedHalfLineC2.fieldG z 2 y) / (n : ℝ))
      (Ici (Y : ℝ)) (y : ℝ) := by
  have h := RadialMagneticNormalization.hasDerivWithinAt_inverse_shifted_jet
    (n := (n : ℝ)) (R := (R : ℝ)) (s := Ici (Y : ℝ)) (u := (y : ℝ))
    (Γ := HalfLineC1.extend (PairedHalfLineC2.fieldG z 0))
    (Γ1 := HalfLineC1.extend (PairedHalfLineC2.fieldG z 1))
    (Γ2 := HalfLineC1.extend (PairedHalfLineC2.fieldG z 2))
    (by simpa only [HalfLineC1.extend_coe, show (0 : Fin 2).castSucc = 0 from rfl,
      show (0 : Fin 2).succ = 1 from rfl] using
        PairedHalfLineC2.hasDerivWithinAt_fieldG z (0 : Fin 2) y)
    (by simpa only [HalfLineC1.extend_coe, show (1 : Fin 2).castSucc = 1 from rfl,
      show (1 : Fin 2).succ = 2 from rfl] using
        PairedHalfLineC2.hasDerivWithinAt_fieldG z (1 : Fin 2) y)
  simp only [HalfLineC1.extend_coe] at h
  refine h.congr_of_mem (fun t ht => ?_) y.property
  rw [derivWithin_exteriorMagneticRaw n hn R z ⟨t, ht⟩,
    HalfLineC1.extend_coe _ ⟨t, ht⟩, HalfLineC1.extend_coe _ ⟨t, ht⟩]

theorem derivWithin_derivWithin_exteriorMagneticRaw (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    derivWithin
      (derivWithin (HalfLineC1.extend (exteriorMagneticRaw n hn R z)) (Ici (Y : ℝ)))
      (Ici (Y : ℝ)) (y : ℝ) =
      (2 * PairedHalfLineC2.fieldG z 1 y +
        ((R : ℝ) + (y : ℝ)) * PairedHalfLineC2.fieldG z 2 y) / (n : ℝ) := by
  exact (hasDerivWithinAt_derivWithin_exteriorMagneticRaw n hn R z y).derivWithin
    (uniqueDiffOn_Ici (Y : ℝ) (y : ℝ) y.property)

end GiantVortex
end
