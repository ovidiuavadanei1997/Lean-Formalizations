module

public import GiantVortex.ExteriorEquations
public import GiantVortex.ExteriorMagneticRawCalculus
public import GiantVortex.PairedHalfLineC2WithinDerivatives
import Mathlib.Tactic.Ring

/-! Equivalence with the literal raw exterior equations on the closed ray.
The derivatives are genuine within derivatives, including at the cutoff. -/

public section
open Set
namespace GiantVortex

/-- The normalized exterior predicate is exactly the source's raw pair of ODEs. -/
theorem exteriorEquations_iff_raw (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) :
    ExteriorEquations R z ↔
      let a : ℝ → ℝ := HalfLineC1.extend (exteriorMagneticRaw n hn R z)
      let H : ℝ → ℝ := HalfLineC1.extend (PairedHalfLineC2.fieldH z 0)
      ∀ y : Ici (Y : ℝ),
        let u : ℝ := (R : ℝ) + (y : ℝ)
        (iteratedDerivWithin 2 a (Ici (Y : ℝ)) (y : ℝ) -
            derivWithin a (Ici (Y : ℝ)) (y : ℝ) / u - 2 * a y =
          -4 * a y * H y + 2 * a y * (H y) ^ 2) ∧
        (iteratedDerivWithin 2 H (Ici (Y : ℝ)) (y : ℝ) +
            derivWithin H (Ici (Y : ℝ)) (y : ℝ) / u - 2 * (β : ℝ) * H y =
          -((n : ℝ) ^ 2 / u ^ 2 * (a y) ^ 2 -
            (n : ℝ) ^ 2 / u ^ 2 * (a y) ^ 2 * H y +
            3 * (β : ℝ) * (H y) ^ 2 - (β : ℝ) * (H y) ^ 3)) := by
  dsimp only [ExteriorEquations]
  apply forall_congr'
  intro y
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  have hu : 0 < (R : ℝ) + (y : ℝ) :=
    add_pos R.property (Y.property.trans_le y.property)
  have ha0 : exteriorMagneticRaw n hn R z y =
      ((R : ℝ) + (y : ℝ)) * PairedHalfLineC2.fieldG z 0 y / (n : ℝ) := by
    exact div_mul_eq_mul_div _ _ _
  have ha2 : iteratedDerivWithin 2
      (HalfLineC1.extend (exteriorMagneticRaw n hn R z)) (Ici (Y : ℝ)) (y : ℝ) =
      (2 * PairedHalfLineC2.fieldG z 1 y +
        ((R : ℝ) + (y : ℝ)) * PairedHalfLineC2.fieldG z 2 y) / (n : ℝ) := by
    change iteratedDerivWithin (1 + 1) _ _ _ = _
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_derivWithin_exteriorMagneticRaw n hn R z y
  have hH1 : derivWithin (HalfLineC1.extend (PairedHalfLineC2.fieldH z 0))
      (Ici (Y : ℝ)) (y : ℝ) = PairedHalfLineC2.fieldH z 1 y := by
    simpa only [show (↑(1 : Fin 3) : ℕ) = 1 from rfl, iteratedDerivWithin_one] using
      PairedHalfLineC2.iteratedDerivWithin_fieldH z (1 : Fin 3) y
  have hH2 : iteratedDerivWithin 2 (HalfLineC1.extend (PairedHalfLineC2.fieldH z 0))
      (Ici (Y : ℝ)) (y : ℝ) = PairedHalfLineC2.fieldH z 2 y :=
    PairedHalfLineC2.iteratedDerivWithin_fieldH z (2 : Fin 3) y
  simp only [ha2, derivWithin_exteriorMagneticRaw n hn R z y, hH1, hH2,
    HalfLineC1.extend_coe, ha0]
  rw [RadialMagneticNormalization.inverse_radial_operator hn0 hu]
  simp only [RadialMagneticNormalization.inverse_magnetic_square hn0 hu]
  apply and_congr
  · constructor
    · intro h
      rw [h]
      ring
    · intro h
      apply mul_left_cancel₀ (div_ne_zero hu.ne' hn0)
      rw [h]
      ring
  · rfl

end GiantVortex
end
