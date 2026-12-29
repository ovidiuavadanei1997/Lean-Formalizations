module

public import GiantVortex.LeftlineScalarForcingGaussianV1
public import GiantVortex.LeftlineForcedScalarResponseV1
public import GiantVortex.LeftlineScalarResponseKernelIdentificationV1
public import GiantVortex.LeftlinePerturbationReflectionV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Produce the same actual scalar response used by the coupled fixed point.
The fixed common Y has two explicit numeric forcing cuts; no additional
cutoff, response, integrability or derivative witness is assumed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoupledModeConstruction

open WeberActualModelKernel PrivateGaussianMoments LeftlineDampedScalarRowV1

/-- Actual Gaussian data produce the literal forced response of the SAME
reflected input, its two true jets, zero normalization, positivity and exact
damped operator identity on the full closed ray. -/
theorem exists_actual_coupled_scalar_response
    {alo ahi klo khi a k Y L B C Q δ : ℝ}
    (hklo : 0 < klo) (hY : 1 ≤ Y) (hL : 0 < L) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hcut1 : (max |4 * alo| |4 * ahi| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo ≤ Y ^ 2)
    (ha : a ∈ Icc alo ahi) (hk : k ∈ Icc klo khi)
    (D E V c p q : C(Iic (-Y), ℝ))
    (hD : ∀ y, HasDerivWithinAt (clamp D) (E y) (Iic (-Y)) y.val)
    (hE : ∀ y, HasDerivWithinAt (clamp E) (V y * D y) (Iic (-Y)) y.val)
    (hDpos : ∀ y, 0 < D y) (hqpos : ∀ y, 0 ≤ q y)
    (hqD : ∀ y, q y * D y = c y * p y)
    (hLower : ∀ y : Iic (-Y), L * density a (k / 2) (-y.val) ≤ D y)
    (hForce : ∀ y, |D y * c y * p y| ≤ B * density (4 * a) (2 * k) (-y.val))
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C)
    (hqGaussian : ∀ t : ℝ, t ≤ -Y → |clamp q t| ≤ Q * exp (-(2 * δ) * t ^ 2))
    (Sop : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hSop : ∀ (F : Ici Y →ᵇ ℝ) (r : Ici Y), Sop F r =
      ∫ t : ℝ in Ici 0, dampedScalarRow D q δ r (projIci 0 t) * F (projIci Y (Y + t)))
    (u : Ici Y →ᵇ ℝ) (hupos : ∀ r, 0 ≤ u r) :
    ∃ w : Iic (-Y) →ᵇ ℝ, ∃ f Sf Sp : C(Iic (-Y), ℝ),
      (∀ y : Iic (-Y), w y = u (projIci Y (-y.val))) ∧ ‖w‖ ≤ ‖u‖ ∧
      (∀ y, f y = D y * q y * w y ∧ f y = c y * p y * w y) ∧
      IntegrableOn (fun t : ℝ => clamp D t * clamp f t) (Iic (-Y)) ∧
      IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t * clamp f t) (Iic (-Y)) ∧
      (∀ y : Iic (-Y),
        Sf y = D y * (∫ s : ℝ in Iic y.val, (clamp D s ^ 2)⁻¹ *
          ∫ t : ℝ in Iic s, clamp D t * clamp f t) ∧
        Sp y = E y * (∫ s : ℝ in Iic y.val, (clamp D s ^ 2)⁻¹ *
          ∫ t : ℝ in Iic s, clamp D t * clamp f t) +
            (∫ t : ℝ in Iic y.val, clamp D t * clamp f t) / D y) ∧
      (∀ y, HasDerivWithinAt (clamp Sf) (Sp y) (Iic (-Y)) y.val ∧
        HasDerivWithinAt (clamp Sp) (V y * Sf y + f y) (Iic (-Y)) y.val) ∧
      Tendsto (fun y : Iic (-Y) => Sf y / D y)
        (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
      (∀ y, 0 ≤ Sf y) ∧
      (∀ y, Sf y / D y = exp (-δ * y.val ^ 2) * Sop u (projIci Y (-y.val))) := by
  obtain ⟨w, hw, hwnorm, _, _⟩ := PerturbationReflection.exists_reflected_bcf u
  have hwproj (y : Iic (-Y)) : w y = u (projIci Y (-y.val)) := by
    rw [hw y, projIci_of_mem (show Y ≤ -y.val by simpa only [neg_neg] using neg_le_neg y.property)]
  have hwpos (y : Iic (-Y)) : 0 ≤ w y := by rw [hwproj]; exact hupos _
  let f : C(Iic (-Y), ℝ) := ⟨fun y => D y * q y * w y,
    (D.continuous.mul q.continuous).mul w.continuous⟩
  have hf (y : Iic (-Y)) : f y = c y * p y * w y := by
    change D y * q y * w y = _
    rw [mul_comm (D y) (q y), hqD y]
  have hforce (y : Iic (-Y)) : |D y * f y| ≤
      (B * ‖w‖) * density (4 * a) (2 * k) (-y.val) := by
    have hy : 0 < -y.val := by have hy : y.val ≤ -Y := y.property; linarith only [hy, hY]
    have hρ := (density_pos (4 * a) (2 * k) hy).le
    have hwa : |w y| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm y
    calc
      |D y * f y| = |D y * c y * p y| * |w y| := by rw [hf]; simp only [abs_mul]; ring
      _ ≤ (B * density (4 * a) (2 * k) (-y.val)) * ‖w‖ :=
        mul_le_mul (hForce y) hwa (abs_nonneg _) (mul_nonneg hB hρ)
      _ = _ := by ring
  have hLowerR (t : ℝ) (ht : t ∈ Iic (-Y)) :
      L * density a (k / 2) (-t) ≤ clamp D t := by
    rw [clamp_apply D ht]; exact hLower ⟨t, ht⟩
  have hForceR (t : ℝ) (ht : t ∈ Iic (-Y)) :
      |clamp D t * clamp f t| ≤ (B * ‖w‖) * density (4 * a) (2 * k) (-t) := by
    rw [clamp_apply D ht, clamp_apply f ht]; exact hforce ⟨t, ht⟩
  have hi := LeftlineScalarForcingGaussianV1.scalar_forcing_outer_bounds
    hklo hY hcut1 hcut2 ha hk (le_rfl : Y ≤ Y) hL (mul_nonneg hB (norm_nonneg w))
    (clamp D) (clamp f) (clamp_continuous D).continuousOn (clamp_continuous f).continuousOn
    hLowerR hForceR
  obtain ⟨Sf, Sp, hform, hjets, hzero⟩ :=
    LeftlineForcedScalarResponseV1.exists_forced_scalar_response D E V f hD hE hDpos hi.1 hi.2.1
  have hclamp (t : ℝ) : clamp D t * clamp f t =
      clamp D t ^ 2 * clamp q t * extendBCF w t := by
    change D _ * (D _ * q _ * w _) = D _ ^ 2 * q _ * w _
    ring
  have hgid : IntegrableOn (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF w t) (Iic (-Y)) := by
    simpa only [← hclamp] using hi.1
  have houterid : IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, clamp D t ^ 2 * clamp q t * extendBCF w t) (Iic (-Y)) := by
    simpa only [← hclamp] using hi.2.1
  have hSfId (y : Iic (-Y)) : Sf y = D y *
      (∫ s : ℝ in Iic y.val, (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t ^ 2 * clamp q t * extendBCF w t) := by
    simpa only [← hclamp] using (hform y).1
  have hid := LeftlineScalarResponseKernelIdentificationV1.actual_response_ratio_eq_damped_integral
    hC (mul_pos (by norm_num) hδ) D q Sf hDpos hK hqGaussian u w hw hgid houterid hSfId δ
  have hfpos (y : Iic (-Y)) : 0 ≤ f y :=
    mul_nonneg (mul_nonneg (hDpos y).le (hqpos y)) (hwpos y)
  have hinnernonneg (s : ℝ) (hs : s ≤ -Y) :
      0 ≤ ∫ t : ℝ in Iic s, clamp D t * clamp f t := by
    apply setIntegral_nonneg measurableSet_Iic
    intro t ht
    have htY := ht.trans hs
    rw [clamp_apply D htY, clamp_apply f htY]
    exact mul_nonneg (hDpos ⟨t, htY⟩).le (hfpos ⟨t, htY⟩)
  have hSfpos (y : Iic (-Y)) : 0 ≤ Sf y := by
    rw [(hform y).1]
    apply mul_nonneg (hDpos y).le
    apply setIntegral_nonneg measurableSet_Iic
    intro s hs
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hinnernonneg s (hs.trans y.property))
  refine ⟨w, f, Sf, Sp, hwproj, hwnorm, fun y => ⟨rfl, hf y⟩,
    hi.1, hi.2.1, hform, hjets, hzero, hSfpos, ?_⟩
  intro y
  rw [hid y, ← hSop u (projIci Y (-y.val))]

end GiantVortex.CoupledModeConstruction

end
