module

public import GiantVortex.ExteriorCoefficientUniqueness
public import GiantVortex.ModifiedBesselAmplitudeInjective

/-! The exact natural-winding amplitude maps are positive and injective.
Consequently the Wronskian limits determine the shifted amplitudes too. -/

public section
open Set
namespace GiantVortex

theorem exteriorMagneticCoefficient_pos_iff (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) (Ahat : ℝ) :
    0 < exteriorMagneticCoefficient n hn R Ahat ↔ 0 < Ahat :=
  ModifiedBessel.magneticCoefficient_pos_iff exteriorMagneticRate R
    ⟨(n : ℝ), Nat.cast_pos.mpr hn⟩ Ahat

theorem exteriorScalarCoefficient_pos_iff (β : Ioo (0 : ℝ) 4)
    (R : Ioi (0 : ℝ)) (Bhat : ℝ) :
    0 < exteriorScalarCoefficient β R Bhat ↔ 0 < Bhat :=
  ModifiedBessel.scalarCoefficient_pos_iff (exteriorScalarRate β) R Bhat

theorem exteriorMagneticCoefficient_injective (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) : Function.Injective (exteriorMagneticCoefficient n hn R) :=
  ModifiedBessel.magneticCoefficient_injective exteriorMagneticRate R
    ⟨(n : ℝ), Nat.cast_pos.mpr hn⟩

theorem exteriorScalarCoefficient_injective (β : Ioo (0 : ℝ) 4)
    (R : Ioi (0 : ℝ)) : Function.Injective (exteriorScalarCoefficient β R) :=
  ModifiedBessel.scalarCoefficient_injective (exteriorScalarRate β) R

theorem exteriorBesselShiftedCoefficients_unique (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    {Ahat Bhat Ahat' Bhat' : ℝ} (z : ExteriorC2Space β Y)
    (h : ExteriorBesselCoefficients n hn R
      (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat) z)
    (h' : ExteriorBesselCoefficients n hn R
      (exteriorMagneticCoefficient n hn R Ahat') (exteriorScalarCoefficient β R Bhat') z) :
    Ahat = Ahat' ∧ Bhat = Bhat' := by
  exact ⟨exteriorMagneticCoefficient_injective n hn R
      (exteriorBesselCoefficients_unique n hn R z h h').1,
    exteriorScalarCoefficient_injective β R
      (exteriorBesselCoefficients_unique n hn R z h h').2⟩

end GiantVortex
end
