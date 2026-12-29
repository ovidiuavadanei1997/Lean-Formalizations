module

public import GiantVortex.ExteriorBesselRates
public import GiantVortex.ModifiedBesselAmplitudeNormalization

noncomputable section
public section
open Set
namespace GiantVortex

@[expose] def exteriorMagneticCoefficient (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) (Ahat : ℝ) : ℝ :=
  ModifiedBessel.magneticCoefficient exteriorMagneticRate R
    ⟨(n : ℝ), Nat.cast_pos.mpr hn⟩ Ahat

end GiantVortex
end
