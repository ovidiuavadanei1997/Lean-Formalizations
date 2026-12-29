module

public import GiantVortex.GaussianHalfLineMoments
public import GiantVortex.MagneticHalfLineCalculus
import Mathlib.Tactic.Ring

/-! Gaussian forcing supplies the noncompact magnetic Green integrability premises. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.GaussianHalfLine

/-- The source Gaussian envelope supplies every finite gap moment of the forcing. -/
theorem forcing_gap_integrable {c p K A : ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2)
    (hF : ContinuousOn F (Ici K))
    (hbound : ∀ s ∈ Ici K,
      |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))))
    (m : ℕ) : IntegrableOn (fun s : ℝ => (s - K) ^ m * F s) (Ici K) := by
  have hd := (polynomial_gaussian_gap_moment hc hK hp le_rfl m).1.const_mul A
  apply hd.mono' ((((continuousOn_id.sub continuousOn_const).pow m).mul hF).aestronglyMeasurable measurableSet_Ici)
  exact (ae_restrict_mem measurableSet_Ici).mono (fun s hs => by
    simpa only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hs),
      mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hbound s hs) (pow_nonneg (sub_nonneg.mpr hs) m))

/-- Integrability and the actual first moment follow from the Gaussian forcing bound. -/
theorem forcing_integrable_and_first_moment {c p K A : ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2)
    (hF : ContinuousOn F (Ici K))
    (hbound : ∀ s ∈ Ici K,
      |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) :
    IntegrableOn F (Ici K) ∧ IntegrableOn (fun s : ℝ => s * F s) (Ici K) := by
  have hi : IntegrableOn F (Ici K) := by
    simpa only [pow_zero, one_mul] using forcing_gap_integrable hc hK hp hF hbound 0
  have hg : IntegrableOn (fun s : ℝ => (s - K) * F s) (Ici K) := by
    simpa only [pow_one] using forcing_gap_integrable hc hK hp hF hbound 1
  exact ⟨hi, (hg.add (hi.const_mul K)).congr_fun
    (fun s _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ici⟩

/-- Gaussian forcing gives an actual noncompact Green solution and unrestricted uniqueness.
The operator norm bound is a separate estimate, not a hypothesis of this construction. -/
theorem magnetic_green_jets_limits_unique {c p K A : ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2)
    (hF : ContinuousOn F (Ici K))
    (hbound : ∀ s ∈ Ici K,
      |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) :
    (∀ x ∈ Ici K,
      IntegrableOn (fun s : ℝ => (s - x) * F s) (Ici x) ∧
      HasDerivWithinAt (fun y : ℝ => ∫ s in Ici y, (s - y) * F s)
        (-(∫ s in Ici x, F s)) (Ici K) x ∧
      HasDerivWithinAt (fun y : ℝ => -(∫ s in Ici y, F s)) (F x) (Ici K) x) ∧
    Tendsto (fun x : ℝ => ∫ s in Ici x, (s - x) * F s) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => -(∫ s in Ici x, F s)) atTop (𝓝 0) ∧
    (∀ u up : ℝ → ℝ,
      (∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x) →
      (∀ x ∈ Ici K, HasDerivWithinAt up (F x) (Ici K) x) →
      Tendsto u atTop (𝓝 0) → Tendsto up atTop (𝓝 0) →
      ∀ x ∈ Ici K, u x = (∫ s in Ici x, (s - x) * F s) ∧
        up x = -(∫ s in Ici x, F s)) := by
  obtain ⟨hi, hm⟩ := forcing_integrable_and_first_moment hc hK hp hF hbound
  exact ⟨(fun x hx => ⟨MagneticHalfLine.green_integrable hi hm hx,
    MagneticHalfLine.green_hasDerivWithinAt hF hi hm hx,
    MagneticHalfLine.greenJet_hasDerivWithinAt hF hi hx⟩),
    MagneticHalfLine.green_tendsto_zero hm,
    (by simpa only [id_eq, neg_zero] using (tendsto_integral_Ici_zero (f := F) tendsto_id).neg),
    (fun u up hu hup hul hupl => MagneticHalfLine.eq_green_of_solution hF hi hm hu hup hul hupl)⟩

end GiantVortex.GaussianHalfLine
end
