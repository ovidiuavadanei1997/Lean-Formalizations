module

public import GiantVortex.ModifiedBesselIRecurrences
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Positivity and growth estimates from the literal modified Bessel I integral. -/

noncomputable section
public section
open MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem I_zero_pos (x : ℝ) : 0 < I 0 x := by
  simpa only [I, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] using
    mul_pos (one_div_pos.mpr Real.pi_pos)
      (intervalIntegral.integral_pos (f := fun t : ℝ => Real.exp (x * Real.cos t))
        Real.pi_pos (by fun_prop) (fun t _ => (Real.exp_pos _).le)
        ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Real.exp_pos _⟩)

private theorem integral_exp_sin_sq_pos (x : ℝ) :
    0 < ∫ t in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos t) * (Real.sin t) ^ 2 := by
  exact intervalIntegral.integral_pos Real.pi_pos (by fun_prop)
    (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    ⟨Real.pi / 2, ⟨(half_pos Real.pi_pos).le, half_le_self Real.pi_pos.le⟩, by
      simpa only [Real.sin_pi_div_two, one_pow, mul_one] using
        Real.exp_pos (x * Real.cos (Real.pi / 2))⟩

theorem I_one_pos {x : ℝ} (hx : 0 < x) : 0 < I 1 x := by
  simpa only [I_one_eq_mul_integral_sin_sq] using
    mul_pos hx (mul_pos (one_div_pos.mpr Real.pi_pos) (integral_exp_sin_sq_pos x))

theorem deriv_I_one_pos (x : ℝ) : 0 < deriv (I 1) x := by
  simpa only [(hasDerivAt_I_one x).deriv] using
    mul_pos (one_div_pos.mpr Real.pi_pos)
      (intervalIntegral.integral_pos
        (f := fun t : ℝ => Real.exp (x * Real.cos t) * (Real.cos t) ^ 2)
        Real.pi_pos (by fun_prop)
        (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by
          simpa only [Real.cos_zero, one_pow, mul_one] using Real.exp_pos x⟩)

theorem deriv_I_zero_pos {x : ℝ} (hx : 0 < x) : 0 < deriv (I 0) x := by
  simpa only [(hasDerivAt_I_zero x).deriv] using I_one_pos hx

private theorem norm_exp_cos_moment_le_exp (ν k : ℕ) (x t : ℝ) :
    ‖Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k‖ ≤
      Real.exp (x * Real.cos t) := by
  simpa only [Real.norm_eq_abs, Real.abs_exp, mul_one] using norm_mul_le_of_le
    (norm_mul_le_of_le (le_refl ‖Real.exp (x * Real.cos t)‖)
      (show ‖Real.cos ((ν : ℝ) * t)‖ ≤ (1 : ℝ) by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one ((ν : ℝ) * t)))
    ((norm_pow_le (Real.cos t) k).trans (pow_le_one₀ (norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one t)))

private theorem exp_mul_cos_le_gaussian {x t : ℝ} (hx : 0 ≤ x)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.exp (x * Real.cos t) ≤
      Real.exp x * Real.exp (-(2 / Real.pi ^ 2 * x) * t ^ 2) := by
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.cos_le_one_sub_mul_cos_sq (by simpa only [abs_of_nonneg ht.1] using ht.2)) hx)).trans_eq ?_
  exact (congrArg Real.exp (by ring)).trans (Real.exp_add x (-(2 / Real.pi ^ 2 * x) * t ^ 2))

private theorem integral_gaussian_interval_le {a : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..Real.pi, Real.exp (-a * t ^ 2)) ≤ Real.sqrt (Real.pi / a) := by
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_gaussian] using
    (setIntegral_le_integral (s := Set.Ioc (0 : ℝ) Real.pi)
      (integrable_exp_neg_mul_sq ha) (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le))

theorem norm_integral_exp_cos_moment_le (ν k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖∫ t in (0 : ℝ)..Real.pi,
      Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k‖ ≤
      Real.exp x * Real.sqrt (Real.pi / (2 / Real.pi ^ 2 * x)) := by
  refine (intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le).trans ?_
  refine (intervalIntegral.integral_mono_on Real.pi_pos.le
    (intervalIntegrable_exp_cos_moment ν k x).norm
    ((by fun_prop : Continuous (fun t : ℝ =>
      Real.exp x * Real.exp (-(2 / Real.pi ^ 2 * x) * t ^ 2))).intervalIntegrable 0 Real.pi)
    (fun t ht => (norm_exp_cos_moment_le_exp ν k x t).trans
      (exp_mul_cos_le_gaussian hx.le ht))).trans ?_
  simpa only [intervalIntegral.integral_const_mul] using
    mul_le_mul_of_nonneg_left (integral_gaussian_interval_le
      (show 0 < 2 / Real.pi ^ 2 * x by positivity)) (Real.exp_pos x).le

private theorem norm_integral_exp_cos_moment_le_sqrt (ν k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖∫ t in (0 : ℝ)..Real.pi,
      Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k‖ ≤
      Real.sqrt (Real.pi / (2 / Real.pi ^ 2)) * (Real.exp x / Real.sqrt x) := by
  refine (norm_integral_exp_cos_moment_le ν k hx).trans_eq ?_
  rw [← div_div, Real.sqrt_div' _ hx.le]
  ring

theorem norm_normalized_exp_cos_moment_le (ν k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖(1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
      Real.exp (x * Real.cos t) * Real.cos ((ν : ℝ) * t) * (Real.cos t) ^ k‖ ≤
      ((1 / Real.pi) * Real.sqrt (Real.pi / (2 / Real.pi ^ 2))) *
        (Real.exp x / Real.sqrt x) := by
  simpa only [mul_assoc] using norm_mul_le_of_le
    (show ‖(1 / Real.pi : ℝ)‖ ≤ 1 / Real.pi by
      simpa only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.pi_pos)] using
        (le_refl (1 / Real.pi)))
    (norm_integral_exp_cos_moment_le_sqrt ν k hx)

theorem exists_uniform_I_growth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℕ) (x : ℝ), 1 ≤ x →
      |I ν x| + |deriv (I ν) x| ≤ C * Real.exp x / Real.sqrt x := by
  refine ⟨2 * ((1 / Real.pi) * Real.sqrt (Real.pi / (2 / Real.pi ^ 2))),
    by positivity, fun ν x hx => ?_⟩
  have h0 : |I ν x| ≤
      ((1 / Real.pi) * Real.sqrt (Real.pi / (2 / Real.pi ^ 2))) *
        (Real.exp x / Real.sqrt x) := by
    simpa only [I, pow_zero, mul_one, Real.norm_eq_abs] using
      norm_normalized_exp_cos_moment_le ν 0 (zero_lt_one.trans_le hx)
  have h1 : |deriv (I ν) x| ≤
      ((1 / Real.pi) * Real.sqrt (Real.pi / (2 / Real.pi ^ 2))) *
        (Real.exp x / Real.sqrt x) := by
    simpa only [(hasDerivAt_I ν x).deriv, pow_one, Real.norm_eq_abs] using
      norm_normalized_exp_cos_moment_le ν 1 (zero_lt_one.trans_le hx)
  exact (add_le_add h0 h1).trans_eq (by ring)

end GiantVortex.ModifiedBessel
end
