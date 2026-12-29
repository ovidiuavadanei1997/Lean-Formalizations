module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open Set MeasureTheory

namespace GiantVortex.RadialRepresentativeOrdinary

/-- AE changes of the two values and two derivative fields preserve each
literal radial energy density and their complete sum. -/
theorem radial_four_energy_densities_ae (n β : ℝ)
    {φ g a h Φ G A H : ℝ → ℝ}
    (hφ : φ =ᵐ[volume.restrict (Ioi 0)] Φ)
    (hg : g =ᵐ[volume.restrict (Ioi 0)] G)
    (ha : a =ᵐ[volume.restrict (Ioi 0)] A)
    (hh : h =ᵐ[volume.restrict (Ioi 0)] H) :
    (fun r : ℝ => n ^ 2 / (2 * r) * (h r) ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun r : ℝ => n ^ 2 / (2 * r) * (H r) ^ 2) ∧
    (fun r : ℝ => r * (g r) ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun r : ℝ => r * (G r) ^ 2) ∧
    (fun r : ℝ => n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun r : ℝ => n ^ 2 / r * (A r) ^ 2 * (Φ r) ^ 2) ∧
    (fun r : ℝ => β / 2 * r * (1 - (φ r) ^ 2) ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun r : ℝ => β / 2 * r * (1 - (Φ r) ^ 2) ^ 2) ∧
    (fun r : ℝ => n ^ 2 / (2 * r) * (h r) ^ 2 + r * (g r) ^ 2 +
      n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2 + β / 2 * r * (1 - (φ r) ^ 2) ^ 2)
      =ᵐ[volume.restrict (Ioi 0)]
    (fun r : ℝ => n ^ 2 / (2 * r) * (H r) ^ 2 + r * (G r) ^ 2 +
      n ^ 2 / r * (A r) ^ 2 * (Φ r) ^ 2 + β / 2 * r * (1 - (Φ r) ^ 2) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hh] with r hr
    rw [hr]
  · filter_upwards [hg] with r hr
    rw [hr]
  · filter_upwards [ha, hφ] with r har hφr
    rw [har, hφr]
  · filter_upwards [hφ] with r hr
    rw [hr]
  · filter_upwards [hφ, hg, ha, hh] with r hφr hgr har hhr
    rw [hφr, hgr, har, hhr]

end GiantVortex.RadialRepresentativeOrdinary

end
