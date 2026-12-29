module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale a fixed smooth cutoff. Changing variables in the integral of
its squared derivative gives the exact inverse-length factor. -/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace GiantVortex.GroundCutoff

/-- A fixed smooth cutoff with the plateau and support used in Lemma 3.7. -/
theorem exists_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ tsupport χ = Icc (-2) 2 ∧
      ∀ x, |x| ≤ 1 → χ x = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun _ => ⟨f.nonneg, f.le_one⟩, ?_, ?_⟩
  · rw [f.tsupport_eq, Real.closedBall_eq_Icc, zero_sub, zero_add]
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hx

/-- The rescaled function is one on a neighborhood of each point
in the interior of its plateau. -/
theorem scale_cutoff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hone : ∀ x, |x| ≤ 1 → χ x = 1) {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ 1 (fun y : ℝ => χ (y / T)) ∧
    HasCompactSupport (fun y : ℝ => χ (y / T)) ∧
    ∀ x, |x| < T → (fun y : ℝ => χ (y / T)) =ᶠ[𝓝 x] fun _ => 1 := by
  refine ⟨hχ.comp (contDiff_id.div_const T), ?_, ?_⟩
  · simpa only [smul_eq_mul, div_eq_inv_mul] using hs.comp_smul (inv_ne_zero hT.ne')
  · intro x hx
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    apply hone
    rw [abs_div, abs_of_pos hT, div_le_one hT]
    exact le_of_lt hy

private theorem scale_derivative_energy {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {T : ℝ} (hT : 0 < T) :
    (∫ x, deriv (fun y : ℝ => χ (y / T)) x ^ 2) = (∫ x, deriv χ x ^ 2) / T := by
  have hd (x : ℝ) : deriv (fun y : ℝ => χ (y / T)) x ^ 2 = deriv χ (x / T) ^ 2 / T ^ 2 := by
    have h := (hχ.differentiable one_ne_zero (x / T)).hasDerivAt.comp x
      ((hasDerivAt_id' x).div_const T)
    change deriv (χ ∘ fun y => y / T) x ^ 2 = _
    rw [h.deriv]
    ring
  simp_rw [hd]
  rw [integral_div, Measure.integral_comp_div (fun y => deriv χ y ^ 2), abs_of_pos hT, smul_eq_mul]
  field_simp

/-- For a common componentwise bound M, the constant in front of M² / T
is three times the derivative energy of the fixed unscaled cutoff. -/
theorem cutoff_bound {χ v w : ℝ → ℝ} {M T : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hone : ∀ x, |x| ≤ 1 → χ x = 1) (hT : 0 < T)
    (hv : Continuous v) (hw : Continuous w)
    (hM : ∀ x, |v x| ≤ M ∧ |w x| ≤ M) :
    (∫ x, deriv (fun y : ℝ => χ (y / T)) x ^ 2 * (2 * v x ^ 2 + w x ^ 2)) ≤
      3 * (∫ x, deriv χ x ^ 2) * M ^ 2 / T := by
  let f : ℝ → ℝ := fun y => χ (y / T)
  obtain ⟨hf, hsupp, _⟩ := scale_cutoff hχ hs hone hT
  have hc : Continuous (fun x => deriv f x ^ 2) := (hf.continuous_deriv le_rfl).fun_pow 2
  have hsc : HasCompactSupport (fun x => deriv f x ^ 2) :=
    hsupp.deriv.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have hi : Integrable (fun x => deriv f x ^ 2 * (2 * v x ^ 2 + w x ^ 2)) :=
    (hc.fun_mul ((continuous_const.fun_mul (hv.fun_pow 2)).fun_add (hw.fun_pow 2)))
      |>.integrable_of_hasCompactSupport (hsc.mul_right (f' := fun x => 2 * v x ^ 2 + w x ^ 2))
  have hi' : Integrable (fun x => deriv f x ^ 2) := hc.integrable_of_hasCompactSupport hsc
  calc
    _ ≤ ∫ x, deriv f x ^ 2 * (3 * M ^ 2) := by
      apply integral_mono hi (hi'.mul_const _)
      intro x
      have hvx := sq_le_sq.mpr ((hM x).1.trans (le_abs_self M))
      have hwx := sq_le_sq.mpr ((hM x).2.trans (le_abs_self M))
      exact mul_le_mul_of_nonneg_left (by linarith only [hvx, hwx]) (sq_nonneg _)
    _ = _ := by
      unfold f
      rw [integral_mul_const, scale_derivative_energy hχ hT]
      ring

end GiantVortex.GroundCutoff

end
