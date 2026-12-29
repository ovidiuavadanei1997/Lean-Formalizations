module

public import GiantVortex.ModifiedBesselAmplitudeNormalization

/-! Injectivity of the positive linear amplitude renormalizations. -/

public section
open Set
namespace GiantVortex.ModifiedBessel

theorem magneticCoefficient_injective (q R n : Ioi (0 : ℝ)) :
    Function.Injective (magneticCoefficient q R n) := by
  apply mul_right_injective₀
  simpa only [magneticCoefficient, mul_one] using
    ((magneticCoefficient_pos_iff q R n 1).mpr zero_lt_one).ne'

theorem scalarCoefficient_injective (q R : Ioi (0 : ℝ)) :
    Function.Injective (scalarCoefficient q R) := by
  apply mul_right_injective₀
  simpa only [scalarCoefficient, mul_one] using
    ((scalarCoefficient_pos_iff q R 1).mpr zero_lt_one).ne'

end GiantVortex.ModifiedBessel
end
