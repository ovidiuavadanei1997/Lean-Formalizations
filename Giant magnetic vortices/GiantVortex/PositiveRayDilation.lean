module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Ordinary positive-ray substitution and transport. No radial profile,
admissibility predicate or physical scale law is defined here. -/

public section

open Set MeasureTheory

namespace GiantVortex.RadialScalingOrdinary

/-- Positive division preserves real integrability on the full positive ray. -/
theorem integrableOn_comp_div_pos_iff (F : ℝ → ℝ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ => F (r / t)) (Ioi 0) ↔ IntegrableOn F (Ioi 0) := by
  simpa only [div_eq_mul_inv, zero_mul] using
    integrableOn_Ioi_comp_mul_right_iff F (0 : ℝ) (inv_pos.mpr ht)

/-- The real positive-ray substitution formula holds for arbitrary functions. -/
theorem integral_comp_div_pos (F : ℝ → ℝ) (t : ℝ) (ht : 0 < t) :
    (∫ r : ℝ in Ioi 0, F (r / t)) = t * ∫ r : ℝ in Ioi 0, F r := by
  simpa only [div_eq_mul_inv, zero_mul, inv_inv, smul_eq_mul] using
    integral_comp_mul_right_Ioi F (0 : ℝ) (inv_pos.mpr ht)

/-- Transport through an actual pointwise scaled substitution. Its equality
premise is discharged by literal algebra in the four-density application. -/
theorem integrableOn_and_integral_eq_of_scaled_comp_div_pos
    {F H : ℝ → ℝ} (t k : ℝ) (ht : 0 < t)
    (hF : IntegrableOn F (Ioi 0))
    (hH : ∀ r : ℝ, 0 < r → H r = k * F (r / t)) :
    IntegrableOn H (Ioi 0) ∧
      (∫ r : ℝ in Ioi 0, H r) = (k * t) * ∫ r : ℝ in Ioi 0, F r := by
  have hscaled : IntegrableOn (fun r : ℝ => k * F (r / t)) (Ioi 0) :=
    ((integrableOn_comp_div_pos_iff F t ht).2 hF).const_mul k
  have heq : EqOn H (fun r : ℝ => k * F (r / t)) (Ioi 0) :=
    fun r hr => hH r hr
  refine ⟨(integrableOn_congr_fun heq measurableSet_Ioi).2 hscaled, ?_⟩
  calc
    _ = ∫ r : ℝ in Ioi 0, k * F (r / t) :=
      setIntegral_congr_fun measurableSet_Ioi heq
    _ = k * (∫ r : ℝ in Ioi 0, F (r / t)) := integral_const_mul k _
    _ = k * (t * ∫ r : ℝ in Ioi 0, F r) := by rw [integral_comp_div_pos F t ht]
    _ = (k * t) * ∫ r : ℝ in Ioi 0, F r := (mul_assoc _ _ _).symm

end GiantVortex.RadialScalingOrdinary

end
