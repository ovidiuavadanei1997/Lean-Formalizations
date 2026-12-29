module

public import GiantVortex.BackwardScalarVariation
public import GiantVortex.BackwardGaussianKernel
public import GiantVortex.BackwardGaussianMoment
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite terminal term and cubic forcing are retained separately in
the manuscript's backward scalar-error estimate. -/

public section
open Set MeasureTheory
namespace GiantVortex

theorem backward_gaussian_error_bound {f a g : ℝ → ℝ} {s T c A R B : ℝ}
    (hs : 1 ≤ s) (hsT : s ≤ T) (hc : 0 < c) (hA : 0 ≤ A) (hR : 0 < R)
    (hf : ContinuousOn f (Icc s T)) (ha : ContinuousOn a (Icc s T))
    (hg : ContinuousOn g (Icc s T))
    (hd : ∀ x ∈ Ioo s T, HasDerivAt f (a x * f x - g x) x)
    (hlower : ∀ t ∈ Icc s T, 2 * c * t ≤ a t)
    (hforcing : ∀ t ∈ Icc s T, |g t| ≤ A / R * (1 + t) ^ 3)
    (hterminal : |f T| ≤ B) :
    |f s| ≤ A / R * (4 / c + 4 / c ^ 2) * (1 + s) ^ 2 +
      B * Real.exp (-c * (T ^ 2 - s ^ 2)) := by
  let k : ℝ → ℝ := fun t => Real.exp (-(∫ v in s..t, a v))
  have hki : ContinuousOn k (Icc s T) := by
    have hi : IntervalIntegrable a volume s T := ContinuousOn.intervalIntegrable_of_Icc hsT ha
    have hp : ContinuousOn (fun t => ∫ v in s..t, a v) (Icc s T) := by
      simpa only [uIcc_of_le hsT] using
        intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    exact Real.continuous_exp.comp_continuousOn hp.neg
  have hk : ∀ t ∈ Icc s T, k t ≤ Real.exp (-c * (t ^ 2 - s ^ 2)) := by
    intro t ht
    have hsub : Icc s t ⊆ Icc s T := fun _ hv => ⟨hv.1, hv.2.trans ht.2⟩
    exact backward_kernel_le_gaussian ht.1 (ha.mono hsub) (fun v hv => hlower v (hsub hv))
  have hsum := backward_scalar_variation hsT hf ha hg hd
  change f s = k T * f T + ∫ t in s..T, k t * g t at hsum
  have habs : |f s| ≤ k T * |f T| + ∫ t in s..T, k t * |g t| := by
    rw [hsum]
    have hh := abs_add_le (k T * f T) (∫ t in s..T, k t * g t)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hh
    have hi := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t => k t * g t) hsT
    have hkabs : ∀ t : ℝ, |k t| = k t := fun t => abs_of_pos (Real.exp_pos _)
    simp only [abs_mul, hkabs] at hi
    change |k T * f T + ∫ t in s..T, k t * g t| ≤ k T * |f T| + |∫ t in s..T, k t * g t| at hh
    linarith only [hh, hi]
  have hterm : k T * |f T| ≤ B * Real.exp (-c * (T ^ 2 - s ^ 2)) := by
    have hh := mul_le_mul (hk T ⟨hsT, le_rfl⟩) hterminal (abs_nonneg _) (Real.exp_pos _).le
    simpa only [mul_comm] using hh
  have hdom : (∫ t in s..T, k t * |g t|) ≤
      ∫ t in s..T, A / R * ((1 + t) ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2))) := by
    apply intervalIntegral.integral_mono_on hsT
      (ContinuousOn.intervalIntegrable_of_Icc hsT (hki.mul hg.abs))
      ((show Continuous (fun t : ℝ => A / R * ((1 + t) ^ 3 * Real.exp (-c * (t ^ 2 - s ^ 2)))) by fun_prop).intervalIntegrable _ _)
    intro t ht
    have hh := mul_le_mul (hk t ht) (hforcing t ht) (abs_nonneg _) (Real.exp_pos _).le
    convert hh using 1
    ring
  rw [intervalIntegral.integral_const_mul] at hdom
  have hm := mul_le_mul_of_nonneg_left (backward_gaussian_cubic_moment hc hs hsT)
    (div_nonneg hA hR.le)
  have hfinal := habs.trans (add_le_add hterm (hdom.trans hm))
  convert hfinal using 1
  ring

end GiantVortex
end
