module

public import GiantVortex.ModifiedBesselModes
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Literal shifted-amplitude normalizations for the radial Bessel modes.
The positive frequency, radius, and magnetic multiplicity are explicit. -/

noncomputable section
public section
open Set
namespace GiantVortex.ModifiedBessel

/-- Source normalization for the coefficient of the magnetic mode. -/
@[expose] def magneticCoefficient (q R n : Ioi (0 : ℝ)) (Ahat : ℝ) : ℝ :=
  Real.sqrt (2 * (q : ℝ) * (R : ℝ) / Real.pi) * (1 / (n : ℝ)) *
    Real.exp ((q : ℝ) * (R : ℝ)) * Ahat

/-- Source normalization for the coefficient of the scalar mode. -/
@[expose] def scalarCoefficient (q R : Ioi (0 : ℝ)) (Bhat : ℝ) : ℝ :=
  Real.sqrt (2 * (q : ℝ) * (R : ℝ) / Real.pi) *
    Real.exp ((q : ℝ) * (R : ℝ)) * Bhat

theorem normalized_magnetic_linear_term (q R n u : Ioi (0 : ℝ)) (Ahat : ℝ) :
    (n : ℝ) / (u : ℝ) * (magneticCoefficient q R n Ahat * k1 q u) =
      Real.sqrt (2 * (q : ℝ) * (R : ℝ) / Real.pi) *
        Real.exp ((q : ℝ) * (R : ℝ)) * Ahat *
          K 1 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ := by
  simp only [magneticCoefficient, k1]
  field_simp [n.property.ne', u.property.ne']

theorem magneticCoefficient_pos_iff (q R n : Ioi (0 : ℝ)) (Ahat : ℝ) :
    0 < magneticCoefficient q R n Ahat ↔ 0 < Ahat := by
  apply mul_pos_iff_of_pos_left
    (mul_pos (mul_pos (Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos (by norm_num) q.property) R.property) Real.pi_pos))
      (one_div_pos.mpr n.property)) (Real.exp_pos _))

theorem scalarCoefficient_pos_iff (q R : Ioi (0 : ℝ)) (Bhat : ℝ) :
    0 < scalarCoefficient q R Bhat ↔ 0 < Bhat := by
  apply mul_pos_iff_of_pos_left
    (mul_pos (Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos (by norm_num) q.property) R.property) Real.pi_pos))
      (Real.exp_pos _))

end GiantVortex.ModifiedBessel
end
