module

public import GiantVortex.PositiveRayDilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Ordinary four-term radial density scaling. The hypotheses are exactly
the four integrability fields of a given source-admissible tuple. This file
does not assert dilation admissibility, existence or a minimizing scale. -/

public section

open Set MeasureTheory

namespace GiantVortex.RadialScalingOrdinary

/-- Positive dilation preserves the four literal radial energy integrability
fields and gives their exact integral factors, with the same four functions. -/
theorem radial_four_energy_terms_dilate_pos
    (n b t : ℝ) (φ g a h : ℝ → ℝ) (ht : 0 < t)
    (hMagnetic : IntegrableOn (fun r : ℝ => n ^ 2 / (2 * r) * (h r) ^ 2) (Ioi 0))
    (hGradient : IntegrableOn (fun r : ℝ => r * (g r) ^ 2) (Ioi 0))
    (hCoupling : IntegrableOn
      (fun r : ℝ => n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2) (Ioi 0))
    (hPotential : IntegrableOn
      (fun r : ℝ => b / 2 * r * (1 - (φ r) ^ 2) ^ 2) (Ioi 0)) :
    (IntegrableOn
      (fun r : ℝ => n ^ 2 / (2 * r) * (h (r / t) / t) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r * (g (r / t) / t) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => n ^ 2 / r * (a (r / t)) ^ 2 * (φ (r / t)) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => b / 2 * r * (1 - (φ (r / t)) ^ 2) ^ 2) (Ioi 0)) ∧
    (∫ r : ℝ in Ioi 0, n ^ 2 / (2 * r) * (h (r / t) / t) ^ 2) =
      (∫ r : ℝ in Ioi 0, n ^ 2 / (2 * r) * (h r) ^ 2) / t ^ 2 ∧
    (∫ r : ℝ in Ioi 0, r * (g (r / t) / t) ^ 2) =
      (∫ r : ℝ in Ioi 0, r * (g r) ^ 2) ∧
    (∫ r : ℝ in Ioi 0, n ^ 2 / r * (a (r / t)) ^ 2 * (φ (r / t)) ^ 2) =
      (∫ r : ℝ in Ioi 0, n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2) ∧
    (∫ r : ℝ in Ioi 0, b / 2 * r * (1 - (φ (r / t)) ^ 2) ^ 2) =
      t ^ 2 * (∫ r : ℝ in Ioi 0, b / 2 * r * (1 - (φ r) ^ 2) ^ 2) := by
  have hMagneticEq (r : ℝ) (hr : 0 < r) :
      n ^ 2 / (2 * r) * (h (r / t) / t) ^ 2 =
        (1 / t ^ 3) * (n ^ 2 / (2 * (r / t)) * (h (r / t)) ^ 2) := by
    field_simp [ht.ne', hr.ne']
  have hGradientEq (r : ℝ) :
      r * (g (r / t) / t) ^ 2 =
        (1 / t) * ((r / t) * (g (r / t)) ^ 2) := by
    field_simp [ht.ne']
  have hCouplingEq (r : ℝ) (hr : 0 < r) :
      n ^ 2 / r * (a (r / t)) ^ 2 * (φ (r / t)) ^ 2 =
        (1 / t) * (n ^ 2 / (r / t) * (a (r / t)) ^ 2 * (φ (r / t)) ^ 2) := by
    field_simp [ht.ne', hr.ne']
  have hPotentialEq (r : ℝ) :
      b / 2 * r * (1 - (φ (r / t)) ^ 2) ^ 2 =
        t * (b / 2 * (r / t) * (1 - (φ (r / t)) ^ 2) ^ 2) := by
    field_simp [ht.ne']
  have hM := integrableOn_and_integral_eq_of_scaled_comp_div_pos
    (F := fun r : ℝ => n ^ 2 / (2 * r) * (h r) ^ 2)
    (H := fun r : ℝ => n ^ 2 / (2 * r) * (h (r / t) / t) ^ 2)
    t (1 / t ^ 3) ht hMagnetic hMagneticEq
  have hG := integrableOn_and_integral_eq_of_scaled_comp_div_pos
    (F := fun r : ℝ => r * (g r) ^ 2)
    (H := fun r : ℝ => r * (g (r / t) / t) ^ 2)
    t (1 / t) ht hGradient (fun r _ => hGradientEq r)
  have hC := integrableOn_and_integral_eq_of_scaled_comp_div_pos
    (F := fun r : ℝ => n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2)
    (H := fun r : ℝ => n ^ 2 / r * (a (r / t)) ^ 2 * (φ (r / t)) ^ 2)
    t (1 / t) ht hCoupling hCouplingEq
  have hV := integrableOn_and_integral_eq_of_scaled_comp_div_pos
    (F := fun r : ℝ => b / 2 * r * (1 - (φ r) ^ 2) ^ 2)
    (H := fun r : ℝ => b / 2 * r * (1 - (φ (r / t)) ^ 2) ^ 2)
    t t ht hPotential (fun r _ => hPotentialEq r)
  refine ⟨⟨hM.1, hG.1, hC.1, hV.1⟩, ?_, ?_, ?_, ?_⟩
  · calc
      _ = ((1 / t ^ 3) * t) *
          (∫ r : ℝ in Ioi 0, n ^ 2 / (2 * r) * (h r) ^ 2) := hM.2
      _ = (∫ r : ℝ in Ioi 0, n ^ 2 / (2 * r) * (h r) ^ 2) / t ^ 2 := by
        field_simp [ht.ne']
  · simpa only [one_div_mul_cancel ht.ne', one_mul] using hG.2
  · simpa only [one_div_mul_cancel ht.ne', one_mul] using hC.2
  · simpa only [pow_two] using hV.2

/-- The exact total energy scale law follows by integrable additivity from
the four produced term identities. No minimum or stationarity is asserted. -/
theorem radial_energy_dilate_pos
    (n b t : ℝ) (φ g a h : ℝ → ℝ) (ht : 0 < t)
    (hMagnetic : IntegrableOn (fun r : ℝ => n ^ 2 / (2 * r) * (h r) ^ 2) (Ioi 0))
    (hGradient : IntegrableOn (fun r : ℝ => r * (g r) ^ 2) (Ioi 0))
    (hCoupling : IntegrableOn
      (fun r : ℝ => n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2) (Ioi 0))
    (hPotential : IntegrableOn
      (fun r : ℝ => b / 2 * r * (1 - (φ r) ^ 2) ^ 2) (Ioi 0)) :
    (∫ r : ℝ in Ioi 0,
      n ^ 2 / (2 * r) * (h (r / t) / t) ^ 2 + r * (g (r / t) / t) ^ 2 +
      n ^ 2 / r * (a (r / t)) ^ 2 * (φ (r / t)) ^ 2 +
      b / 2 * r * (1 - (φ (r / t)) ^ 2) ^ 2) =
      (∫ r : ℝ in Ioi 0, n ^ 2 / (2 * r) * (h r) ^ 2) / t ^ 2 +
      (∫ r : ℝ in Ioi 0, r * (g r) ^ 2) +
      (∫ r : ℝ in Ioi 0, n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2) +
      t ^ 2 * (∫ r : ℝ in Ioi 0, b / 2 * r * (1 - (φ r) ^ 2) ^ 2) := by
  obtain ⟨⟨hM, hG, hC, hV⟩, hMI, hGI, hCI, hVI⟩ :=
    radial_four_energy_terms_dilate_pos n b t φ g a h ht
      hMagnetic hGradient hCoupling hPotential
  have hMG : IntegrableOn
      (fun r : ℝ => n ^ 2 / (2 * r) * (h (r / t) / t) ^ 2 +
        r * (g (r / t) / t) ^ 2) (Ioi 0) := hM.fun_add hG
  have hMGC : IntegrableOn
      (fun r : ℝ => n ^ 2 / (2 * r) * (h (r / t) / t) ^ 2 +
        r * (g (r / t) / t) ^ 2 + n ^ 2 / r * (a (r / t)) ^ 2 * (φ (r / t)) ^ 2)
      (Ioi 0) := hMG.fun_add hC
  rw [integral_add hMGC hV,
    integral_add hMG hC, integral_add hM hG,
    hMI, hGI, hCI, hVI]

end GiantVortex.RadialScalingOrdinary

end
