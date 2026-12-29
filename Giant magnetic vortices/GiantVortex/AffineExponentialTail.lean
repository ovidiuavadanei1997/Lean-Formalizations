module

public import GiantVortex.WeightedExponentialTail
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

/-! Generic exponential tail moments with a translated lower endpoint. -/

public section
open Set MeasureTheory
namespace GiantVortex

/-- Translation of the endpoint preserves exponential tail integrability. -/
theorem shifted_exponential_tail_integrable {c y : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => Real.exp (-c * (s - y))) (Ioi y) := by
  change Integrable (fun s : ℝ => Real.exp (-c * (s - y))) (volume.restrict (Ioi y))
  simpa only [mul_sub, neg_mul, sub_neg_eq_add, Real.exp_add] using
    (integrableOn_exp_mul_Ioi (a := -c) (neg_neg_of_pos hc) y).mul_const (Real.exp (c * y))

/-- The translated exponential has the same total mass for every endpoint. -/
theorem shifted_exponential_tail_integral {c y : ℝ} (hc : 0 < c) :
    (∫ s : ℝ in Ioi y, Real.exp (-c * (s - y))) = 1 / c := by
  have hform : (fun s : ℝ => Real.exp (-c * (s - y))) =
      (fun s : ℝ => Real.exp (-c * s) * Real.exp (c * y)) := by
    funext s
    rw [show -c * (s - y) = -c * s + c * y by ring, Real.exp_add]
  rw [hform, integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
  rw [neg_div_neg_eq, div_mul_eq_mul_div, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero]

/-- An affine factor in the translated coordinate remains integrable. -/
theorem affine_exponential_tail_integrable {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    IntegrableOn (fun s : ℝ => (1 + s - y) * Real.exp (-c * (s - y))) (Ioi y) := by
  have h₀ := shifted_exponential_tail_integrable (y := y) hc
  have h₁ := weighted_exponential_tail_integrable hc hy
  have h := (h₀.add h₁).sub (h₀.const_mul y)
  apply h.congr_fun _ measurableSet_Ioi
  intro s _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Exact mass of an affine factor times a translated exponential. -/
theorem affine_exponential_tail_integral {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    (∫ s : ℝ in Ioi y, (1 + s - y) * Real.exp (-c * (s - y))) =
      1 / c + 1 / c ^ 2 := by
  have h₀ := shifted_exponential_tail_integrable (y := y) hc
  have h₁ := weighted_exponential_tail_integrable hc hy
  have hsum : IntegrableOn (fun s : ℝ =>
      Real.exp (-c * (s - y)) + s * Real.exp (-c * (s - y))) (Ioi y) := by
    apply (h₀.add h₁).congr_fun _ measurableSet_Ioi
    intro s _
    simp only [Pi.add_apply]
  have hform : (fun s : ℝ => (1 + s - y) * Real.exp (-c * (s - y))) =
      (fun s : ℝ => Real.exp (-c * (s - y)) + s * Real.exp (-c * (s - y)) -
        y * Real.exp (-c * (s - y))) := by
    funext s
    ring
  rw [hform, integral_sub hsum (h₀.const_mul y), integral_add h₀ h₁,
    integral_const_mul, shifted_exponential_tail_integral hc,
    weighted_exponential_tail_integral hc hy]
  ring

/-- Including the finite endpoint does not change tail integrability. -/
theorem affine_exponential_tail_integrable_Ici {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    IntegrableOn (fun s : ℝ => (1 + s - y) * Real.exp (-c * (s - y))) (Ici y) :=
  (integrableOn_Ici_iff_integrableOn_Ioi (f :=
    fun s : ℝ => (1 + s - y) * Real.exp (-c * (s - y)))).mpr
      (affine_exponential_tail_integrable hc hy)

/-- The closed-ray integral has the same exact affine exponential mass. -/
theorem affine_exponential_tail_integral_Ici {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    (∫ s : ℝ in Ici y, (1 + s - y) * Real.exp (-c * (s - y))) =
      1 / c + 1 / c ^ 2 := by
  rw [integral_Ici_eq_integral_Ioi, affine_exponential_tail_integral hc hy]

/-- A continuous real row with an affine exponential majorant is integrable,
and its integral is bounded by the exact mass of that majorant. -/
theorem affine_exponential_dominated_tail {c y D : ℝ} {H : ℝ → ℝ}
    (hc : 0 < c) (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hH : ContinuousOn H (Ici y))
    (hbound : ∀ s ∈ Ici y, |H s| ≤ D * (1 + s - y) * Real.exp (-c * (s - y))) :
    IntegrableOn H (Ici y) ∧ |∫ s : ℝ in Ici y, H s| ≤ D * (1 / c + 1 / c ^ 2) := by
  have hmajor : IntegrableOn
      (fun s : ℝ => D * (1 + s - y) * Real.exp (-c * (s - y))) (Ici y) := by
    change Integrable _ _
    simpa only [mul_assoc] using (affine_exponential_tail_integrable_Ici hc hy).const_mul D
  have hnorm : ∀ᵐ s ∂volume.restrict (Ici y),
      ‖H s‖ ≤ D * (1 + s - y) * Real.exp (-c * (s - y)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
    simpa only [Real.norm_eq_abs] using hbound s hs
  have hi : IntegrableOn H (Ici y) := by
    apply Integrable.mono hmajor (hH.aestronglyMeasurable measurableSet_Ici)
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
    have hlin : 0 ≤ 1 + s - y := by
      simpa only [add_sub_assoc] using add_nonneg zero_le_one (sub_nonneg.mpr hs)
    have hpos : 0 ≤ D * (1 + s - y) * Real.exp (-c * (s - y)) :=
      mul_nonneg (mul_nonneg hD hlin) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact hbound s hs
  have hmass : (∫ s : ℝ in Ici y, D * (1 + s - y) * Real.exp (-c * (s - y))) =
      D * (1 / c + 1 / c ^ 2) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, affine_exponential_tail_integral_Ici hc hy]
  refine ⟨hi, ?_⟩
  simpa only [Real.norm_eq_abs, hmass] using norm_integral_le_of_norm_le hmajor hnorm

/-- The same row bound applies when the endpoint is omitted. -/
theorem affine_exponential_dominated_tail_Ioi {c y D : ℝ} {H : ℝ → ℝ}
    (hc : 0 < c) (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hH : ContinuousOn H (Ici y))
    (hbound : ∀ s ∈ Ici y, |H s| ≤ D * (1 + s - y) * Real.exp (-c * (s - y))) :
    IntegrableOn H (Ioi y) ∧ |∫ s : ℝ in Ioi y, H s| ≤ D * (1 / c + 1 / c ^ 2) := by
  obtain ⟨hi, hb⟩ := affine_exponential_dominated_tail hc hy hD hH hbound
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi (f := H)).mp hi, ?_⟩
  simpa only [integral_Ici_eq_integral_Ioi] using hb

/-- Real norm formulation of the closed-ray row estimate. -/
theorem affine_exponential_dominated_tail_norm {c y D : ℝ} {H : ℝ → ℝ}
    (hc : 0 < c) (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hH : ContinuousOn H (Ici y))
    (hbound : ∀ s ∈ Ici y, |H s| ≤ D * (1 + s - y) * Real.exp (-c * (s - y))) :
    IntegrableOn H (Ici y) ∧ ‖∫ s : ℝ in Ici y, H s‖ ≤ D * (1 / c + 1 / c ^ 2) := by
  simpa only [Real.norm_eq_abs] using affine_exponential_dominated_tail hc hy hD hH hbound

end GiantVortex
