module

public import GiantVortex.LeftlineGaussianForcingPreludeV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual scalar forcing and outer-integral Gaussian bounds

The two numerical cutoffs are supplied by the preceding elementary helper
and selected internally by the final theorem. No improper integrability,
weighted membership or normalized derivative is assumed. The lower Gaussian
amplitude factor L^-2 remains explicit. The actual outer derivative comes
from the second genuine integrability/FTC application.
-/

public section

open Real Set Filter MeasureTheory

namespace GiantVortex.LeftlineScalarForcingGaussianV1

open PrivateGaussianMoments LeftlineGaussianForcingPreludeV1

/-- The actual source estimates6.1-6.3 on a numerical common-cutoff carrier.
Both Gaussian moment estimates come directly from the canonical uniform
moment API; every analytical object is integrated only after actual L1. -/
theorem scalar_forcing_outer_bounds
    {alo ahi klo khi Y0 a k Y L F : ℝ} (hklo : 0 < klo)
    (hY0 : 1 ≤ Y0)
    (hcut1 : (max |4 * alo| |4 * ahi| + 2) / (2 * klo) ≤ Y0 ^ 2)
    (hcut2 : (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo ≤ Y0 ^ 2)
    (ha : a ∈ Icc alo ahi) (hk : k ∈ Icc klo khi) (hYY : Y0 ≤ Y)
    (hL : 0 < L) (hF : 0 ≤ F) (D f : ℝ → ℝ)
    (hcD : ContinuousOn D (Iic (-Y))) (hcf : ContinuousOn f (Iic (-Y)))
    (hLower : ∀ y ∈ Iic (-Y), L * density a (k / 2) (-y) ≤ D y)
    (hForce : ∀ y ∈ Iic (-Y), |D y * f y| ≤ F * density (4 * a) (2 * k) (-y)) :
    IntegrableOn (fun y : ℝ => D y * f y) (Iic (-Y)) ∧
      IntegrableOn (fun y : ℝ => (D y ^ 2)⁻¹ * ∫ t : ℝ in Iic y, D t * f t) (Iic (-Y)) ∧
      ∀ y ∈ Iic (-Y),
        |∫ t : ℝ in Iic y, D t * f t| ≤
          (F / (2 * klo)) * density (4 * a - 1) (2 * k) (-y) ∧
        |(D y ^ 2)⁻¹ * ∫ t : ℝ in Iic y, D t * f t| ≤
          ((L ^ 2)⁻¹ * (F / (2 * klo))) * density (2 * a - 1) k (-y) ∧
        |∫ s : ℝ in Iic y, (D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, D t * f t| ≤
          ((L ^ 2)⁻¹ * (F / (2 * klo ^ 2))) * density (2 * a - 2) k (-y) ∧
        HasDerivWithinAt (fun x : ℝ =>
          ∫ s : ℝ in Iic x, (D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, D t * f t)
          ((D y ^ 2)⁻¹ * ∫ t : ℝ in Iic y, D t * f t) (Iic (-Y)) y := by
  have hY : 0 < Y := zero_lt_one.trans_le (hY0.trans hYY)
  have hkpos : 0 < k := hklo.trans_le hk.1
  have h2lo : 0 < 2 * klo := mul_pos (by norm_num) hklo
  have h2k : 0 < 2 * k := mul_pos (by norm_num) hkpos
  have ha1 : 4 * a ∈ Icc (4 * alo) (4 * ahi) :=
    ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have hk1 : 2 * k ∈ Icc (2 * klo) (2 * khi) :=
    ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have ha2 : 2 * a - 1 ∈ Icc (2 * alo - 1) (2 * ahi - 1) :=
    ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have hm1 (x : ℝ) (hx : Y0 ≤ x) :
      zeroth (4 * a) (2 * k) x ≤ density (4 * a - 1) (2 * k) x / (2 * klo) :=
    (uniform_moment_bounds (4 * alo) (4 * ahi) (2 * klo) (2 * khi) Y0
      h2lo hY0 hcut1 (4 * a) ha1 (2 * k) hk1 x hx).1.2
  have hm2 (x : ℝ) (hx : Y0 ≤ x) :
      zeroth (2 * a - 1) k x ≤ density (2 * a - 2) k x / klo := by
    simpa only [show (2 * a - 1) - 1 = 2 * a - 2 by ring] using
      (uniform_moment_bounds (2 * alo - 1) (2 * ahi - 1) klo khi Y0
        hklo hY0 hcut2 (2 * a - 1) ha2 k hk x hx).1.2
  have hcDf : ContinuousOn (fun y : ℝ => D y * f y) (Iic (-Y)) := by
    apply (hcD.mul hcf).congr
    intro y hy
    simp only [Pi.mul_apply]
  have hFirst := reflected_gaussian_primitive h2k hY hF
    (fun y : ℝ => D y * f y) hcDf hForce
  let H : ℝ → ℝ := fun y => ∫ t : ℝ in Iic y, D t * f t
  let C1 : ℝ := F / (2 * klo)
  let T : ℝ := (L ^ 2)⁻¹ * C1
  have hC1 : 0 ≤ C1 := div_nonneg hF h2lo.le
  have hT : 0 ≤ T := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hC1
  have hXY (y : ℝ) (hy : y ∈ Iic (-Y)) : Y0 ≤ -y := by
    have hyle : y ≤ -Y := hy
    have hny : Y ≤ -y := by simpa only [neg_neg] using neg_le_neg hyle
    exact hYY.trans hny
  have hHbound : ∀ y ∈ Iic (-Y), |H y| ≤ C1 * density (4 * a - 1) (2 * k) (-y) := by
    intro y hy
    calc
      |H y| ≤ F * zeroth (4 * a) (2 * k) (-y) := (hFirst.2 y hy).1
      _ ≤ F * (density (4 * a - 1) (2 * k) (-y) / (2 * klo)) :=
        mul_le_mul_of_nonneg_left (hm1 (-y) (hXY y hy)) hF
      _ = _ := by dsimp only [C1]; ring
  have hDpos (y : ℝ) (hy : y ∈ Iic (-Y)) : 0 < D y := by
    have hyneg : y < 0 := hy.trans_lt (neg_neg_of_pos hY)
    exact (mul_pos hL (density_pos a (k / 2) (neg_pos.mpr hyneg))).trans_le (hLower y hy)
  have hOuterBound : ∀ y ∈ Iic (-Y),
      |(D y ^ 2)⁻¹ * H y| ≤ T * density (2 * a - 1) k (-y) := by
    intro y hy
    have hyneg : y < 0 := hy.trans_lt (neg_neg_of_pos hY)
    have hrpos := density_pos a (k / 2) (neg_pos.mpr hyneg)
    have hlpos : 0 < L * density a (k / 2) (-y) := mul_pos hL hrpos
    have hinv : (D y ^ 2)⁻¹ ≤ ((L * density a (k / 2) (-y)) ^ 2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos (hDpos y hy)) (sq_pos_of_pos hlpos)).2
        ((sq_le_sq₀ hlpos.le (hDpos y hy).le).2 (hLower y hy))
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc
      (D y ^ 2)⁻¹ * |H y| ≤
          ((L * density a (k / 2) (-y)) ^ 2)⁻¹ *
            (C1 * density (4 * a - 1) (2 * k) (-y)) :=
        mul_le_mul hinv (hHbound y hy) (abs_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
      _ = ((L ^ 2)⁻¹ * C1) *
          ((density a (k / 2) (-y) ^ 2)⁻¹ * density (4 * a - 1) (2 * k) (-y)) := by
        rw [mul_pow, mul_inv_rev]
        ring
      _ = _ := by rw [inverse_square_density_product a k (neg_pos.mpr hyneg)]
  have hcH : ContinuousOn H (Iic (-Y)) :=
    fun y hy => (hFirst.2 y hy).2.continuousWithinAt
  have hnD : ∀ y ∈ Iic (-Y), D y ^ 2 ≠ 0 := fun y hy => pow_ne_zero 2 (hDpos y hy).ne'
  have hcOuter : ContinuousOn (fun y : ℝ => (D y ^ 2)⁻¹ * H y) (Iic (-Y)) := by
    apply (((hcD.pow 2).inv₀ hnD).mul hcH).congr
    intro y hy
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
  have hSecond := reflected_gaussian_primitive hkpos hY hT
    (fun y : ℝ => (D y ^ 2)⁻¹ * H y) hcOuter hOuterBound
  have hFdiv : (F / (2 * klo)) / klo = F / (2 * klo ^ 2) := by
    rw [div_div]
    congr 1
    ring
  have hTdiv : T / klo = (L ^ 2)⁻¹ * (F / (2 * klo ^ 2)) := by
    calc
      T / klo = (L ^ 2)⁻¹ * ((F / (2 * klo)) / klo) := by dsimp only [T, C1]; ring
      _ = _ := by rw [hFdiv]
  refine ⟨hFirst.1, hSecond.1, ?_⟩
  intro y hy
  refine ⟨hHbound y hy, hOuterBound y hy, ?_, (hSecond.2 y hy).2⟩
  calc
    |∫ s : ℝ in Iic y, (D s ^ 2)⁻¹ * H s| ≤ T * zeroth (2 * a - 1) k (-y) :=
      (hSecond.2 y hy).1
    _ ≤ T * (density (2 * a - 2) k (-y) / klo) :=
      mul_le_mul_of_nonneg_left (hm2 (-y) (hXY y hy)) hT
    _ = (T / klo) * density (2 * a - 2) k (-y) := by ring
    _ = _ := by rw [hTdiv]

/-- The complete uniform numerical-window conclusion: ONE cutoff is selected
before all powers, Gaussian rates, amplitudes and actual D/f inputs.
The two common constants are explicitly1/(2*klo) and1/(2*klo²), with L^-2
kept separate. No outer integrability or derivative estimate is a premise. -/
theorem exists_uniform_scalar_forcing_bounds (alo ahi klo khi : ℝ) (hklo : 0 < klo) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ a ∈ Icc alo ahi, ∀ k ∈ Icc klo khi,
      ∀ Y : ℝ, Y0 ≤ Y → ∀ L F : ℝ, 0 < L → 0 ≤ F → ∀ D f : ℝ → ℝ,
      ContinuousOn D (Iic (-Y)) → ContinuousOn f (Iic (-Y)) →
      (∀ y ∈ Iic (-Y), L * density a (k / 2) (-y) ≤ D y) →
      (∀ y ∈ Iic (-Y), |D y * f y| ≤ F * density (4 * a) (2 * k) (-y)) →
      IntegrableOn (fun y : ℝ => D y * f y) (Iic (-Y)) ∧
      IntegrableOn (fun y : ℝ => (D y ^ 2)⁻¹ * ∫ t : ℝ in Iic y, D t * f t) (Iic (-Y)) ∧
      ∀ y ∈ Iic (-Y),
        |∫ t : ℝ in Iic y, D t * f t| ≤
          (F / (2 * klo)) * density (4 * a - 1) (2 * k) (-y) ∧
        |(D y ^ 2)⁻¹ * ∫ t : ℝ in Iic y, D t * f t| ≤
          ((L ^ 2)⁻¹ * (F / (2 * klo))) * density (2 * a - 1) k (-y) ∧
        |∫ s : ℝ in Iic y, (D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, D t * f t| ≤
          ((L ^ 2)⁻¹ * (F / (2 * klo ^ 2))) * density (2 * a - 2) k (-y) ∧
        HasDerivWithinAt (fun x : ℝ =>
          ∫ s : ℝ in Iic x, (D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, D t * f t)
          ((D y ^ 2)⁻¹ * ∫ t : ℝ in Iic y, D t * f t) (Iic (-Y)) y := by
  obtain ⟨Y0, hY0, hcut1, hcut2⟩ := exists_common_gaussian_forcing_cutoff alo ahi klo hklo
  refine ⟨Y0, hY0, ?_⟩
  intro a ha k hk Y hYY L F hL hF D f hcD hcf hLower hForce
  exact scalar_forcing_outer_bounds hklo hY0 hcut1 hcut2 ha hk hYY hL hF D f hcD hcf hLower hForce

end GiantVortex.LeftlineScalarForcingGaussianV1

end
