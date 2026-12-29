module

public import GiantVortex.ScalarGaussianSquareBound
public import GiantVortex.RadialGaussianTailBounds
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrable Gaussian majorants on arbitrary measurable subsets of a left tail. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalCalculus

theorem memLp_two_of_scalar_gaussian_bound {f : ℝ → ℝ} {s : Set ℝ} {L A c : ℝ}
    (hs : MeasurableSet s) (hsL : s ⊆ Ici L) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hc : 0 < c) (hm : AEStronglyMeasurable f (volume.restrict s))
    (hbound : ∀ x ∈ s, |f x| ≤ A * (1 + x) ^ 2 * Real.exp (-c * x ^ 2)) :
    MemLp f 2 (volume.restrict s) := by
  have hi := IntegrableOn.mono_set ((RadialCore.gaussian_moment_integrableOn 4
    (show 0 < 2 * c by linarith only [hc]) (zero_lt_one.trans_le hL)).const_mul
      (16 * A ^ 2)) hsL
  apply (memLp_two_iff_integrable_sq hm).mpr (hi.mono' (hm.pow 2) ?_)
  exact (ae_restrict_mem hs).mono (fun x hx => by
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs, mul_assoc] using
      scalar_gaussian_sq_le (hL.trans (hsL hx)) hA (hbound x hx))

theorem scalar_gaussian_pair_integral_le {f g : ℝ → ℝ} {s : Set ℝ} {L A c : ℝ}
    (hs : MeasurableSet s) (hsL : s ⊆ Ici L) (hL : 1 ≤ L) (hA : 0 ≤ A) (hc : 0 < c)
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s))
    (hbound : ∀ x ∈ s,
      |f x| ≤ A * (1 + x) ^ 2 * Real.exp (-c * x ^ 2) ∧
      |g x| ≤ A * (1 + x) ^ 2 * Real.exp (-c * x ^ 2)) :
    (∫ x in s, f x ^ 2 + g x ^ 2) ≤
      (32 * A ^ 2 * ∫ x in Ici (1 : ℝ), x ^ 4 * Real.exp (-c * x ^ 2)) *
        Real.exp (-c * L ^ 2) := by
  have hi := (RadialCore.gaussian_moment_integrableOn 4
    (show 0 < 2 * c by linarith only [hc]) (zero_lt_one.trans_le hL)).const_mul
      (32 * A ^ 2)
  have hb := setIntegral_mono_on (hf.integrable_sq.add hg.integrable_sq)
    (IntegrableOn.mono_set hi hsL) hs (fun x hx => by
      simpa only [Pi.add_def, mul_assoc] using scalar_gaussian_pair_sq_le
        (hL.trans (hsL hx)) hA (hbound x hx).1 (hbound x hx).2)
  have hsub := setIntegral_mono_set hi (Filter.Eventually.of_forall (fun x =>
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (sq_nonneg A))
      (mul_nonneg (by nlinarith only [sq_nonneg (x ^ 2)])
        (Real.exp_pos _).le))) hsL.eventuallySubset
  have ht := mul_le_mul_of_nonneg_left (RadialCore.gaussian_moment_tail_le 4
    (show 0 < 2 * c by linarith only [hc]) hL)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (sq_nonneg A))
  have htotal := hb.trans (hsub.trans (by simpa only [integral_const_mul] using ht))
  simpa only [Pi.add_def, mul_div_cancel_left₀ c (by norm_num : (2 : ℝ) ≠ 0),
    mul_assoc] using htotal

end GiantVortex.IntervalCalculus
end
