module

public import GiantVortex.ExteriorBesselGreenNonlinear
public import GiantVortex.ExteriorBesselLinearPair
import Mathlib.Tactic.Ring

/-! Evaluate the nonlinear Volterra correction at the closed cutoff. The
constant is chosen before the cutoff, the amplitudes and the solution. -/

public section
open Set MeasureTheory
namespace GiantVortex

/-- The exponentially weighted deviations from the two normalized linear
modes are controlled by the norm of the nonlinear Green response alone. -/
theorem exists_uniform_physical_amplitude_volterra_error (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n, ∀ a b : ℝ, ∀ z : ExteriorC2Space β Y,
        ExteriorVolterraRelation n hn R (exteriorMagneticCoefficient n hn R a)
          (exteriorScalarCoefficient β R b) z z →
        |Real.exp (Real.sqrt 2 * (Y : ℝ)) * (PairedHalfLineC2.fieldG z 0 ⟨Y, le_rfl⟩ -
          a * (Real.sqrt (2 * Real.sqrt 2 * (R : ℝ) / Real.pi) *
            Real.exp (Real.sqrt 2 * (R : ℝ)) *
            ∫ t in Ioi (0 : ℝ), Real.cosh t ^ 1 *
              Real.exp (-(Real.sqrt 2 * ((R : ℝ) + (Y : ℝ))) * Real.cosh t)))| +
        |Real.exp (Real.sqrt (2 * (β : ℝ)) * (Y : ℝ)) * (PairedHalfLineC2.fieldH z 0 ⟨Y, le_rfl⟩ -
          b * (Real.sqrt (2 * Real.sqrt (2 * (β : ℝ)) * (R : ℝ) / Real.pi) *
            Real.exp (Real.sqrt (2 * (β : ℝ)) * (R : ℝ)) *
            ∫ t in Ioi (0 : ℝ), Real.cosh t ^ 0 *
              Real.exp (-(Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + (Y : ℝ))) * Real.cosh t)))| ≤
          C * (17 * ‖z‖ ^ 2 + 7 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) := by
  obtain ⟨C, hC, hgreen⟩ := exists_uniform_nonlinear_green_response ρ hρ
  obtain ⟨_, _, hlinear⟩ := ModifiedBessel.exists_uniform_exterior_linear_pair
  refine ⟨C, hC, ?_⟩
  intro β R Y hgap hR hmR hμR n hn a b z hrel
  obtain ⟨l, _, hl⟩ := hlinear β n hn R Y hR hmR hμR a b
  obtain ⟨w, hwn, hw, _⟩ := hgreen β R Y hgap hR hmR hμR n hn z
  have heq : z = l + w := by
    refine exteriorVolterraRelation_unique_output n hn R hrel ?_
    intro y
    obtain ⟨hiG, hiH, hwG, hwH⟩ := hw y
    obtain ⟨hlG, hlH, _⟩ := hl y
    refine ⟨hiG, hiH, ?_, ?_⟩
    · have hc : (n : ℝ) / ((R : ℝ) + (y : ℝ)) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
          (add_pos R.property (Y.property.trans_le y.property)).ne'
      apply mul_left_cancel₀ hc
      rw [exteriorMagneticRaw_normalized, (exterior_fields_add l w 0 y).1,
        hlG, ← exteriorMagneticRaw_normalized n hn R w y, hwG]
      simp only [zero_mul, zero_add, mul_add]
    · rw [(exterior_fields_add l w 0 y).2, hlH, hwH]
      simp only [zero_mul, sub_eq_add_neg]
      ring
  let y : Ici (Y : ℝ) := ⟨Y, le_rfl⟩
  apply le_trans _ hwn
  rw [heq, (exterior_fields_add l w 0 y).1, (exterior_fields_add l w 0 y).2,
    (hl y).1, (hl y).2.1, ModifiedBessel.magnetic_linear_term_eq_integral,
    ModifiedBessel.scalar_linear_term_eq_integral]
  have hw0 := PairedHalfLineC2.pointwise_pair_le_norm w 0 y
  rw [← PairedHalfLineC2.fieldG_div_weight w 0 y (PairedHalfLineC2.expWeight_pos _ _ y).ne',
    ← PairedHalfLineC2.fieldH_div_weight w 0 y (PairedHalfLineC2.expWeight_pos _ _ y).ne'] at hw0
  simp only [y, pow_one, pow_zero, one_mul, add_sub_cancel_left,
    PairedHalfLineC2.expWeight, ContinuousMap.coe_mk, mul_neg, Real.exp_neg,
    div_inv_eq_mul, mul_comm] at hw0 ⊢
  exact hw0

end GiantVortex
end
