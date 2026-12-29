module

public import GiantVortex.ExteriorVolterraIntegralCharacterization
public import GiantVortex.ExteriorBesselPolynomialSources
public import GiantVortex.ModifiedBesselGreenKernels
public import GiantVortex.ExteriorBesselScaledModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact normalization of the source's forward Volterra integrands. -/

public section
open Set MeasureTheory
namespace GiantVortex

/-- The actual magnetic integrand becomes the normalized magnetic polynomial
under the change from the raw magnetic field to Γ. -/
theorem exterior_magnetic_integrand_normalized (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y s : Ici (Y : ℝ)) :
    (n : ℝ) / ((R : ℝ) + (y : ℝ)) * exteriorMagneticIntegrand n hn R z y s =
      if (y : ℝ) ≤ (s : ℝ) then
        ModifiedBessel.normalizedMagneticGreenQuotient exteriorMagneticRate
          (exteriorRadialCoordinate R Y y) (exteriorRadialCoordinate R Y s) *
          (-4 * PairedHalfLineC2.fieldG z 0 s * PairedHalfLineC2.fieldH z 0 s +
            2 * PairedHalfLineC2.fieldG z 0 s * (PairedHalfLineC2.fieldH z 0 s) ^ 2)
      else 0 := by
  by_cases hys : (y : ℝ) ≤ (s : ℝ)
  · have hrad : exteriorRadialCoordinate R Y y ≤ exteriorRadialCoordinate R Y s :=
      add_le_add le_rfl hys
    rw [ite_eq_left hys]
    have hsource := ExteriorPolynomial.magnetic_raw_source_normalized n hn R z s
    rw [exteriorMagneticIntegrand, exteriorMagneticGreen, ite_eq_left hrad]
    rw [← hsource, ModifiedBessel.normalizedMagneticGreenQuotient]
    change (n : ℝ) / ((R : ℝ) + (y : ℝ)) * (_ * _) =
      (((R : ℝ) + (s : ℝ)) / ((R : ℝ) + (y : ℝ)) * _) *
        ((n : ℝ) / ((R : ℝ) + (s : ℝ)) * _)
    change (n : ℝ) / ((R : ℝ) + (y : ℝ)) *
      (ModifiedBessel.magneticGreenQuotient exteriorMagneticRate
        (exteriorRadialCoordinate R Y y) (exteriorRadialCoordinate R Y s) * _) = _
    field_simp [(add_pos R.property (Y.property.trans_le y.property)).ne',
      (add_pos R.property (Y.property.trans_le s.property)).ne']
  · rw [ite_eq_right hys, exteriorMagneticIntegrand_eq_zero_of_lt n hn R z y s
      (lt_of_not_ge hys), mul_zero]

/-- The scalar integrand contains the positive polynomial; the Volterra
relation itself subtracts its integral. -/
theorem exterior_scalar_integrand_normalized (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y s : Ici (Y : ℝ)) :
    exteriorScalarIntegrand n hn R z y s =
      if (y : ℝ) ≤ (s : ℝ) then
        ModifiedBessel.scalarGreenQuotient (exteriorScalarRate β)
          (exteriorRadialCoordinate R Y y) (exteriorRadialCoordinate R Y s) *
          ((PairedHalfLineC2.fieldG z 0 s) ^ 2 -
            (PairedHalfLineC2.fieldG z 0 s) ^ 2 * PairedHalfLineC2.fieldH z 0 s +
            3 * (β : ℝ) * (PairedHalfLineC2.fieldH z 0 s) ^ 2 -
            (β : ℝ) * (PairedHalfLineC2.fieldH z 0 s) ^ 3)
      else 0 := by
  by_cases hys : (y : ℝ) ≤ (s : ℝ)
  · have hrad : exteriorRadialCoordinate R Y y ≤ exteriorRadialCoordinate R Y s :=
      add_le_add le_rfl hys
    rw [ite_eq_left hys]
    simp only [exteriorScalarIntegrand, exteriorScalarGreen, ite_eq_left hrad]
    rw [ExteriorPolynomial.scalar_raw_square_normalized n hn R z s]
    rfl
  · rw [ite_eq_right hys, exteriorScalarIntegrand_eq_zero_of_lt n hn R z y s
      (lt_of_not_ge hys)]

/-- Literal real-variable formula for the normalized magnetic quotient. -/
theorem exterior_normalized_magnetic_kernel_literal (R Y : Ioi (0 : ℝ))
    (y s : Ici (Y : ℝ)) :
    ModifiedBessel.normalizedMagneticGreenQuotient exteriorMagneticRate
      (exteriorRadialCoordinate R Y y) (exteriorRadialCoordinate R Y s) =
    ((R : ℝ) + (s : ℝ)) *
      ((∫ t in Ioi (0 : ℝ), Real.cosh t *
        Real.exp (-(Real.sqrt 2 * ((R : ℝ) + (y : ℝ))) * Real.cosh t)) *
        ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + (s : ℝ))) -
      ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + (y : ℝ))) *
        (∫ t in Ioi (0 : ℝ), Real.cosh t *
          Real.exp (-(Real.sqrt 2 * ((R : ℝ) + (s : ℝ))) * Real.cosh t))) := by
  rw [ModifiedBessel.normalizedMagneticGreenQuotient_eq,
    ModifiedBessel.K_one_eq_integral, ModifiedBessel.K_one_eq_integral]
  rfl

/-- Literal real-variable formula for the scalar quotient. -/
theorem exterior_scalar_kernel_literal (β : Ioo (0 : ℝ) 4) (R Y : Ioi (0 : ℝ))
    (y s : Ici (Y : ℝ)) :
    ModifiedBessel.scalarGreenQuotient (exteriorScalarRate β)
      (exteriorRadialCoordinate R Y y) (exteriorRadialCoordinate R Y s) =
    ((R : ℝ) + (s : ℝ)) *
      ((∫ t in Ioi (0 : ℝ),
        Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (y : ℝ))) * Real.cosh t)) *
        ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (s : ℝ))) -
      ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (y : ℝ))) *
        (∫ t in Ioi (0 : ℝ),
          Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (s : ℝ))) * Real.cosh t))) := by
  rw [ModifiedBessel.scalarGreenQuotient_eq,
    ModifiedBessel.K_zero_eq_integral, ModifiedBessel.K_zero_eq_integral]
  rfl

/-- Transport actual convergence and the integral through a nonzero constant
normalization and the forward half-line indicator. -/
theorem integrable_integral_of_normalized_forward (Y : ℝ) (y : Ici Y)
    (f : Ici Y → ℝ) (g : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (heq : ∀ s : Ici Y, c * f s = if (y : ℝ) ≤ (s : ℝ) then g s else 0)
    (hg : IntegrableOn g (Ici (y : ℝ))) :
    let μ := Measure.comap (fun s : Ici Y => (s : ℝ)) volume
    Integrable f μ ∧ c * (∫ s : Ici Y, f s ∂μ) = ∫ t in Ici (y : ℝ), g t := by
  intro μ
  let v : Ici Y → ℝ := fun s => if (y : ℝ) ≤ (s : ℝ) then g s else 0
  have hv : Integrable v μ :=
    (HalfLineSubtypeIntegral.integrable_forward_iff_Ici Y y g).mpr hg
  have hfv : f = fun s => c⁻¹ * v s := by
    funext s
    dsimp only [v]
    rw [← heq s]
    simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨hfv ▸ hv.const_mul c⁻¹, ?_⟩
  rw [← integral_const_mul]
  exact (integral_congr_ae (Filter.Eventually.of_forall heq)).trans
    (HalfLineSubtypeIntegral.integral_forward_eq_Ici Y y g)

/-- Addition in the exact carrier adds every physical derivative coordinate. -/
theorem exterior_fields_add {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z w : ExteriorC2Space β Y) (j : Fin 3) (y : Ici (Y : ℝ)) :
    PairedHalfLineC2.fieldG (z + w) j y =
      PairedHalfLineC2.fieldG z j y + PairedHalfLineC2.fieldG w j y ∧
    PairedHalfLineC2.fieldH (z + w) j y =
      PairedHalfLineC2.fieldH z j y + PairedHalfLineC2.fieldH w j y := by
  constructor
  · change PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt 2) y *
      ((z.val j y).fst + (w.val j y).fst) = _
    rw [PairedHalfLineC2.fieldG_apply, PairedHalfLineC2.fieldG_apply, mul_add]
  · change PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt (2 * (β : ℝ))) y *
      ((z.val j y).snd + (w.val j y).snd) = _
    rw [PairedHalfLineC2.fieldH_apply, PairedHalfLineC2.fieldH_apply, mul_add]

/-- Subtraction in the exact carrier subtracts every physical derivative coordinate. -/
theorem exterior_fields_sub {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z w : ExteriorC2Space β Y) (j : Fin 3) (y : Ici (Y : ℝ)) :
    PairedHalfLineC2.fieldG (z - w) j y =
      PairedHalfLineC2.fieldG z j y - PairedHalfLineC2.fieldG w j y ∧
    PairedHalfLineC2.fieldH (z - w) j y =
      PairedHalfLineC2.fieldH z j y - PairedHalfLineC2.fieldH w j y := by
  constructor
  · change PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt 2) y *
      ((z.val j y).fst - (w.val j y).fst) = _
    rw [PairedHalfLineC2.fieldG_apply, PairedHalfLineC2.fieldG_apply, mul_sub]
  · change PairedHalfLineC2.expWeight (Y : ℝ) (Real.sqrt (2 * (β : ℝ))) y *
      ((z.val j y).snd - (w.val j y).snd) = _
    rw [PairedHalfLineC2.fieldH_apply, PairedHalfLineC2.fieldH_apply, mul_sub]

end GiantVortex
end
