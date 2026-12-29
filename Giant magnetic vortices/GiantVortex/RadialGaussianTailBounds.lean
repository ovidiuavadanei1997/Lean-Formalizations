module

public import GiantVortex.RadialGaussianMoments
public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian moment tails retaining the moving lower endpoint. A loss in the
positive exponential rate absorbs polynomial weights uniformly. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem gaussian_moment_tail_le (j : ℕ) {c η : ℝ} (hc : 0 < c) (hη : 1 ≤ η) :
    (∫ t in Ici η, t ^ j * Real.exp (-c * t ^ 2)) ≤
      (∫ t in Ici (1 : ℝ), t ^ j * Real.exp (-(c / 2) * t ^ 2)) *
        Real.exp (-(c / 2) * η ^ 2) := by
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have hc2 : 0 < c / 2 := half_pos hc
  have hi := gaussian_moment_integrableOn j hc hη0
  have hi2 := gaussian_moment_integrableOn j hc2 hη0
  have hp : ∀ t ∈ Ici η, t ^ j * Real.exp (-c * t ^ 2) ≤
      Real.exp (-(c / 2) * η ^ 2) * (t ^ j * Real.exp (-(c / 2) * t ^ 2)) := by
    intro t ht
    have hsq : η ^ 2 ≤ t ^ 2 := (sq_le_sq₀ hη0.le (hη0.le.trans ht)).mpr ht
    have he : Real.exp (-c * t ^ 2) ≤
        Real.exp (-(c / 2) * η ^ 2) * Real.exp (-(c / 2) * t ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le])
    calc
      _ ≤ t ^ j * (Real.exp (-(c / 2) * η ^ 2) * Real.exp (-(c / 2) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left he (pow_nonneg (hη0.le.trans ht) j)
      _ = _ := by ring
  have hm := setIntegral_mono_on hi (hi2.const_mul (Real.exp (-(c / 2) * η ^ 2))) measurableSet_Ici hp
  rw [integral_const_mul] at hm
  have hs : (∫ t in Ici η, t ^ j * Real.exp (-(c / 2) * t ^ 2)) ≤
      ∫ t in Ici (1 : ℝ), t ^ j * Real.exp (-(c / 2) * t ^ 2) :=
    setIntegral_mono_set (gaussian_moment_integrableOn j hc2 zero_lt_one)
      ((ae_restrict_mem measurableSet_Ici).mono (fun t ht =>
        mul_nonneg (pow_nonneg (zero_le_one.trans ht) j) (Real.exp_pos _).le))
      (Ici_subset_Ici.mpr hη).eventuallySubset
  exact hm.trans ((mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (mul_comm _ _))

theorem exists_scaled_deep_core_gaussian_bound {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ D > 0, ∀ R : ℝ, 2 ≤ R → ∀ η : ℝ, 0 ≤ η → η ≤ R / 2 → ∀ I : ℝ,
      I ≤ (3 / 2) * A * R * Real.exp (-c * R ^ 2 / 4) →
        R ^ 3 * I ≤ D * Real.exp (-(c / 2) * η ^ 2) := by
  obtain ⟨D, hD, hslow⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound 4
    (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hA) (show c / 8 < c / 4 by linarith only [hc])
  refine ⟨D, hD, ?_⟩
  intro R hR η hη hηR I hI
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 2).trans hR
  have hpow : R ^ 4 ≤ Real.sqrt (1 + R ^ 2) ^ 4 :=
    pow_le_pow_left₀ hR0 (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg R])) 4
  have hscaled : R ^ 3 * I ≤
      (3 / 2 * A) * R ^ 4 * Real.exp (-(c / 4) * R ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hI (pow_nonneg hR0 3)
    convert h using 1
    ring
  have hbound : R ^ 3 * I ≤ D * Real.exp (-(c / 8) * R ^ 2) :=
    hscaled.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le).trans (hslow R))
  have hsq : 4 * η ^ 2 ≤ R ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2 * η) hR0).mpr
      (show 2 * η ≤ R by linarith only [hηR])
    nlinarith only [h]
  exact hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le])) hD.le)

theorem exists_weighted_gaussian_bound {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ C > 0, ∀ η : ℝ, 0 ≤ η → ∀ x : ℝ,
      x ≤ K * Real.exp (-c * η ^ 2) →
        (1 + η) * x ≤ C * Real.exp (-(c / 2) * η ^ 2) := by
  obtain ⟨C, hC, hslow⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound 1
    (mul_pos (by norm_num : (0 : ℝ) < 2) hK) (show c / 2 < c by linarith only [hc])
  refine ⟨C, hC, ?_⟩
  intro η hη x hx
  have hOne : 1 ≤ Real.sqrt (1 + η ^ 2) := Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg η])
  have hEta : η ≤ Real.sqrt (1 + η ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [])
  have hweight : 1 + η ≤ 2 * Real.sqrt (1 + η ^ 2) := by linarith only [hOne, hEta]
  calc
    (1 + η) * x ≤ (1 + η) * (K * Real.exp (-c * η ^ 2)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ (2 * Real.sqrt (1 + η ^ 2)) * (K * Real.exp (-c * η ^ 2)) :=
      mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = (2 * K) * Real.sqrt (1 + η ^ 2) ^ 1 * Real.exp (-c * η ^ 2) := by ring
    _ ≤ C * Real.exp (-(c / 2) * η ^ 2) := hslow η

end GiantVortex.RadialCore
end
