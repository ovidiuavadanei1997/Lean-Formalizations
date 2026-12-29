module

public import GiantVortex.FiniteWeberAction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Literal closed kernels for the terminal and initial finite Volterra maps. -/

public section

open Set Real
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

@[expose] noncomputable def terminalKernel (p : ℝ → ℝ) (a x s : ℝ) : ℝ :=
  (1 - exp (-2 * (action p a s - action p a x))) / (2 * p s)

@[expose] noncomputable def initialKernel (p : ℝ → ℝ) (a x s : ℝ) : ℝ :=
  (1 - exp (-2 * (action p a x - action p a s))) / (2 * p s)

theorem exponential_kernel_bounds {z P : ℝ} (hz : 0 ≤ z) (hP : 0 < P) :
    0 ≤ (1 - exp (-2 * z)) / (2 * P) ∧
      (1 - exp (-2 * z)) / (2 * P) ≤ 1 / (2 * P) := by
  have he : exp (-2 * z) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hz)
  exact ⟨div_nonneg (sub_nonneg.mpr he) (mul_pos zero_lt_two hP).le,
    div_le_div_of_nonneg_right (sub_le_self 1 (exp_pos _).le)
      (mul_pos zero_lt_two hP).le⟩

theorem terminalKernel_bounds {p : ℝ → ℝ} {a x s : ℝ}
    (hS : action p a x ≤ action p a s) (hp : 0 < p s) :
    0 ≤ terminalKernel p a x s ∧ terminalKernel p a x s ≤ 1 / (2 * p s) := by
  exact exponential_kernel_bounds (sub_nonneg.mpr hS) hp

theorem initialKernel_bounds {p : ℝ → ℝ} {a x s : ℝ}
    (hS : action p a s ≤ action p a x) (hp : 0 < p s) :
    0 ≤ initialKernel p a x s ∧ initialKernel p a x s ≤ 1 / (2 * p s) := by
  exact exponential_kernel_bounds (sub_nonneg.mpr hS) hp

theorem terminalKernel_factorization (p : ℝ → ℝ) (a x s : ℝ) :
    terminalKernel p a x s = 1 / (2 * p s) -
      exp (2 * action p a x) * (exp (-2 * action p a s) / (2 * p s)) := by
  have he : -2 * (action p a s - action p a x) =
      2 * action p a x + -2 * action p a s := by ring
  rw [terminalKernel, he, exp_add]
  ring

theorem initialKernel_factorization (p : ℝ → ℝ) (a x s : ℝ) :
    initialKernel p a x s = 1 / (2 * p s) -
      exp (-2 * action p a x) * (exp (2 * action p a s) / (2 * p s)) := by
  have he : -2 * (action p a x - action p a s) =
      -2 * action p a x + 2 * action p a s := by ring
  rw [initialKernel, he, exp_add]
  ring

theorem continuousOn_terminalKernel {p : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (x : ℝ) : ContinuousOn (terminalKernel p a x) (Icc a b) := by
  exact (continuousOn_const.sub (continuous_exp.comp_continuousOn
    (continuousOn_const.mul ((HasDerivWithinAt.continuousOn
      (fun s hs => hasDerivWithinAt_action p hp hs)).sub continuousOn_const)))).div
        (continuousOn_const.mul hp)
        (fun s hs => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 s hs).ne')

theorem continuousOn_initialKernel {p : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (x : ℝ) : ContinuousOn (initialKernel p a x) (Icc a b) := by
  exact (continuousOn_const.sub (continuous_exp.comp_continuousOn
    (continuousOn_const.mul (continuousOn_const.sub (HasDerivWithinAt.continuousOn
      (fun s hs => hasDerivWithinAt_action p hp hs)))))).div
        (continuousOn_const.mul hp)
        (fun s hs => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 s hs).ne')

end GiantVortex.FiniteWeberVolterra

end
