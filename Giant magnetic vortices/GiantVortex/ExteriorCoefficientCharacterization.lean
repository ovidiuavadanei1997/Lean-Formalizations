module

public import GiantVortex.ExteriorCoefficientLimits
public import GiantVortex.ExteriorMagneticRawCalculus

/-! Identification of the coefficient observables with actual first
derivatives of the raw fields on the closed shifted ray. -/

public section
open Set
namespace GiantVortex

theorem exteriorMagneticWronskianCoefficient_eq (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    exteriorMagneticWronskianCoefficient n hn R z y =
      (exteriorMagneticRaw n hn R z y *
          deriv (fun v : ℝ => v * ModifiedBessel.I 1 (Real.sqrt 2 * v))
            ((R : ℝ) + (y : ℝ)) -
        derivWithin (HalfLineC1.extend (exteriorMagneticRaw n hn R z))
          (Ici (Y : ℝ)) (y : ℝ) * exteriorMagneticGrowth (exteriorRadialCoordinate R Y y)) /
        ((R : ℝ) + (y : ℝ)) := by
  rw [derivWithin_exteriorMagneticRaw]
  rfl

theorem exteriorScalarWronskianCoefficient_eq (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    exteriorScalarWronskianCoefficient R z y =
      ((R : ℝ) + (y : ℝ)) * (PairedHalfLineC2.fieldH z 0 y *
          deriv (fun v : ℝ => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * v))
            ((R : ℝ) + (y : ℝ)) -
        derivWithin (HalfLineC1.extend (PairedHalfLineC2.fieldH z 0))
          (Ici (Y : ℝ)) (y : ℝ) * exteriorScalarGrowth β (exteriorRadialCoordinate R Y y)) := by
  have hH : derivWithin (HalfLineC1.extend (PairedHalfLineC2.fieldH z 0))
      (Ici (Y : ℝ)) (y : ℝ) = PairedHalfLineC2.fieldH z 1 y := by
    simpa only [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl] using
      (PairedHalfLineC2.hasDerivWithinAt_fieldH z (0 : Fin 2) y).derivWithin
        (uniqueDiffOn_Ici (Y : ℝ) (y : ℝ) y.property)
  rw [hH]
  rfl

end GiantVortex
end
