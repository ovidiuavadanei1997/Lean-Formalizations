module

public import GiantVortex.GaussianMagneticHalfLine
public import GiantVortex.ScalarMagneticWeightedMoments

/-! The manuscript's magnetic moment estimate on the full half-line. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.GaussianHalfLine

theorem abs_integral_Ici_le_of_interval_bound {a B : ℝ} {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ici a))
    (hb : ∀ T, a ≤ T → |∫ s in a..T, f s| ≤ B) :
    |∫ s in Ici a, f s| ≤ B := by
  simpa only [integral_Ici_eq_integral_Ioi] using le_of_tendsto
    ((intervalIntegral_tendsto_integral_Ioi a
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hi) tendsto_id).abs)
    ((eventually_ge_atTop a).mono (fun T hT => hb T hT))

/-- Separate bounds for the value and velocity, with the source 1/K gain. -/
theorem magnetic_green_weighted_bounds {c p K A : ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici K))
    (hbound : ∀ s ∈ Ici K,
      |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) :
    ∀ x ∈ Ici K,
      |∫ s in Ici x, (s - x) * F s| ≤
        (8 / c ^ 2 / K) * A * ((1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))) ∧
      |-(∫ s in Ici x, F s)| ≤
        (2 / c / K) * A * ((1 + x) * ((1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)))) := by
  have hi := forcing_integrable_and_first_moment hc hK hp hF hbound
  refine fun x hx => ⟨abs_integral_Ici_le_of_interval_bound
    (MagneticHalfLine.green_integrable hi.1 hi.2 hx) (fun T hT => ?_), ?_⟩
  · convert MagneticWeighted.integral_le_of_gap_moment (G := fun s => s - x) zero_le_one hA (hK.trans hx) hT 1
      (fun s hs => by simp only [one_mul, pow_one, le_refl, abs_of_nonneg (sub_nonneg.mpr hs.1)])
      (fun s hs => (hbound s (hx.trans hs.1)).trans_eq (mul_assoc _ _ _).symm)
      (by simpa only [pow_one] using MagneticWeighted.gap_moment_normalized_value hc hK hp hx hT)
      using 1; ring
  · rw [abs_neg]
    refine abs_integral_Ici_le_of_interval_bound (hi.1.mono_set (Ici_subset_Ici.mpr hx))
      (fun T hT => ?_)
    convert MagneticWeighted.integral_le_of_gap_moment (G := fun _ => 1) zero_le_one hA
      (hK.trans hx) hT 0 (fun _ _ => by norm_num)
      (fun s hs => (hbound s (hx.trans hs.1)).trans_eq (mul_assoc _ _ _).symm)
      (by simpa only [pow_zero, one_mul] using
        MagneticWeighted.tail_moment_normalized_velocity hc hK hp hx hT)
      using 1 <;> simp only [one_mul]; ring

end GiantVortex.GaussianHalfLine
end
