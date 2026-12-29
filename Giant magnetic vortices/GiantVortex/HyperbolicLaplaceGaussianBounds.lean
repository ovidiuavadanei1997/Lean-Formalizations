module

public import GiantVortex.HyperbolicLaplaceMoments
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sharp exponential and square-root upper bounds for literal hyperbolic
Laplace moments, obtained by comparison with a Gaussian on the positive ray. -/

public section
open Set MeasureTheory
namespace GiantVortex.HyperbolicLaplace

/-- A Gaussian majorant with constants depending only on the moment order. -/
theorem cosh_pow_exp_le_gaussian (k : ℕ) {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    Real.cosh t ^ k * Real.exp (-x * Real.cosh t) ≤
      Real.exp ((k : ℝ) ^ 2 - x) * Real.exp (-(x / 4) * t ^ 2) := by
  refine (mul_le_mul_of_nonneg_right (cosh_pow_le_exp k ht)
    (Real.exp_pos (-x * Real.cosh t)).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (quadratic_le_cosh ht) (by linarith : 0 ≤ x),
    sq_nonneg (t - 2 * (k : ℝ)), mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg t)]

theorem integral_gaussian_quarter {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(x / 4) * t ^ 2)) =
      Real.sqrt Real.pi / Real.sqrt x := by
  rw [integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hx.le,
    show Real.sqrt (4 : ℝ) = 2 from
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)]
  simp only [div_div, div_mul_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]

/-- The literal moment has the sharp exponential rate and inverse square-root scale. -/
theorem integral_cosh_pow_exp_bounds (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (∫ t : ℝ in Ioi 0, Real.cosh t ^ k * Real.exp (-x * Real.cosh t)) ∧
      (∫ t : ℝ in Ioi 0, Real.cosh t ^ k * Real.exp (-x * Real.cosh t)) ≤
        (Real.exp ((k : ℝ) ^ 2) * Real.sqrt Real.pi) * Real.exp (-x) / Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hcmp := setIntegral_mono_on (integrable_cosh_pow_exp hx0 k)
    ((integrable_exp_neg_mul_sq (div_pos hx0 (by norm_num : (0 : ℝ) < 4))).integrableOn.const_mul
      (Real.exp ((k : ℝ) ^ 2 - x))) measurableSet_Ioi
    (fun t ht => cosh_pow_exp_le_gaussian k hx ht.le)
  refine ⟨integral_nonneg (fun t => mul_nonneg (pow_nonneg (Real.cosh_pos t).le k)
    (Real.exp_pos (-x * Real.cosh t)).le), ?_⟩
  calc
    (∫ t : ℝ in Ioi 0, Real.cosh t ^ k * Real.exp (-x * Real.cosh t)) ≤
        ∫ t : ℝ in Ioi 0, Real.exp ((k : ℝ) ^ 2 - x) * Real.exp (-(x / 4) * t ^ 2) := hcmp
    _ = Real.exp ((k : ℝ) ^ 2 - x) * (Real.sqrt Real.pi / Real.sqrt x) := by
      rw [integral_const_mul, integral_gaussian_quarter hx0]
    _ = (Real.exp ((k : ℝ) ^ 2) * Real.sqrt Real.pi) * Real.exp (-x) / Real.sqrt x := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem exists_integral_cosh_pow_exp_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      0 ≤ (∫ t : ℝ in Ioi 0, Real.cosh t ^ k * Real.exp (-x * Real.cosh t)) ∧
        (∫ t : ℝ in Ioi 0, Real.cosh t ^ k * Real.exp (-x * Real.cosh t)) ≤
          C * Real.exp (-x) / Real.sqrt x := by
  exact ⟨Real.exp ((k : ℝ) ^ 2) * Real.sqrt Real.pi,
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos),
    fun x hx => integral_cosh_pow_exp_bounds k hx⟩

end GiantVortex.HyperbolicLaplace
end
