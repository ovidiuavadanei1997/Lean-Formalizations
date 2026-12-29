module

public import GiantVortex.ModifiedBesselModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Literal forward radial Green kernels. The smooth quotients are kept
separate from the forward indicators: derivatives at the diagonal concern
the quotients, not an asserted two-sided derivative of the indicators.
Their denominators are the exact radial Wronskians. -/

noncomputable section
public section
open Set
namespace GiantVortex.ModifiedBessel

/-- Magnetic quotient with Wronskian denominator `s`. -/
@[expose] def magneticGreenQuotient (q u s : Ioi (0 : ℝ)) : ℝ :=
  (k1 q u * i1 q s - i1 q u * k1 q s) / (s : ℝ)

/-- Scalar quotient with Wronskian denominator `s⁻¹`. -/
@[expose] def scalarGreenQuotient (q u s : Ioi (0 : ℝ)) : ℝ :=
  (k0 q u * i0 q s - i0 q u * k0 q s) / (s : ℝ)⁻¹

/-- Forward magnetic kernel, including the source's forward indicator. -/
@[expose] def forwardMagneticGreen (q u s : Ioi (0 : ℝ)) : ℝ :=
  if u ≤ s then magneticGreenQuotient q u s else 0

/-- Forward scalar kernel, including the source's forward indicator. -/
@[expose] def forwardScalarGreen (q u s : Ioi (0 : ℝ)) : ℝ :=
  if u ≤ s then scalarGreenQuotient q u s else 0

/-- Magnetic quotient after the source's normalization `Γ = n*a/u`. -/
@[expose] def normalizedMagneticGreenQuotient (q u s : Ioi (0 : ℝ)) : ℝ :=
  (s : ℝ) / (u : ℝ) * magneticGreenQuotient q u s

theorem magneticGreenQuotient_self (q u : Ioi (0 : ℝ)) :
    magneticGreenQuotient q u u = 0 := by
  simp only [magneticGreenQuotient, mul_comm, sub_self, zero_div]

theorem scalarGreenQuotient_self (q u : Ioi (0 : ℝ)) :
    scalarGreenQuotient q u u = 0 := by
  simp only [scalarGreenQuotient, mul_comm, sub_self, zero_div]

theorem normalizedMagneticGreenQuotient_eq (q u s : Ioi (0 : ℝ)) :
    normalizedMagneticGreenQuotient q u s = (s : ℝ) *
      (K 1 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ * I 1 ((q : ℝ) * (s : ℝ)) -
        I 1 ((q : ℝ) * (u : ℝ)) * K 1 ⟨(q : ℝ) * (s : ℝ), mul_pos q.property s.property⟩) := by
  simp only [normalizedMagneticGreenQuotient, magneticGreenQuotient, k1, i1]
  field_simp [u.property.ne', s.property.ne']

theorem scalarGreenQuotient_eq (q u s : Ioi (0 : ℝ)) :
    scalarGreenQuotient q u s = (s : ℝ) *
      (K 0 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ * I 0 ((q : ℝ) * (s : ℝ)) -
        I 0 ((q : ℝ) * (u : ℝ)) * K 0 ⟨(q : ℝ) * (s : ℝ), mul_pos q.property s.property⟩) := by
  simp only [scalarGreenQuotient, k0, i0, div_inv_eq_mul, mul_comm]

theorem normalized_magnetic_source (q u s : Ioi (0 : ℝ))
    (n F : ℝ) (hn : n ≠ 0) :
    n / (u : ℝ) * magneticGreenQuotient q u s * ((s : ℝ) / n * F) =
      normalizedMagneticGreenQuotient q u s * F := by
  simp only [normalizedMagneticGreenQuotient]
  field_simp [hn, u.property.ne']

end GiantVortex.ModifiedBessel
end
