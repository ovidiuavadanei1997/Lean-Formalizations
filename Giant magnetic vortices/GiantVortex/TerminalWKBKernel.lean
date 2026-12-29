module

public import GiantVortex.FiniteWeberVolterraKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! The terminal WKB kernel on a half-line, extended causally by zero.
The maximum makes the zero branch continuous at the diagonal. -/

public section
open Set Real MeasureTheory
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

@[expose] noncomputable def causalKernel (p : ℝ → ℝ) (L x s : ℝ) : ℝ :=
  (1 - exp (-2 * max (action p L s - action p L x) 0)) / (2 * p s)

theorem causalKernel_bounds {p : ℝ → ℝ} {L x s : ℝ} (hp : 0 < p s) :
    0 ≤ causalKernel p L x s ∧ causalKernel p L x s ≤ 1 / (2 * p s) := by
  exact exponential_kernel_bounds (le_max_right _ _) hp

theorem causalKernel_eq_terminalKernel {p : ℝ → ℝ} {L x s : ℝ}
    (hS : action p L x ≤ action p L s) :
    causalKernel p L x s = terminalKernel p L x s := by
  simp only [causalKernel, terminalKernel, max_eq_left (sub_nonneg.mpr hS)]

theorem causalKernel_eq_zero {p : ℝ → ℝ} {L x s : ℝ}
    (hS : action p L s ≤ action p L x) : causalKernel p L x s = 0 := by
  simp only [causalKernel, max_eq_right (sub_nonpos.mpr hS), mul_zero,
    exp_zero, sub_self, zero_div]

theorem continuous_causalKernel {p : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, p s ≠ 0) (L : ℝ) :
    Continuous (fun z : ℝ × ℝ => causalKernel p L z.1 z.2) := by
  have hS : Continuous (action p L) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hp.integral_hasStrictDerivAt L x).hasDerivAt.continuousAt
  exact (continuous_const.sub (continuous_exp.comp (continuous_const.mul
    (((hS.comp continuous_snd).sub (hS.comp continuous_fst)).max continuous_const)))).div
      (continuous_const.mul (hp.comp continuous_snd))
      (fun z => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 z.2))

theorem monotone_action {p : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 ≤ p s) (L : ℝ) : Monotone (action p L) := by
  exact monotone_of_hasDerivAt_nonneg
    (fun x => (hp.integral_hasStrictDerivAt L x).hasDerivAt) hp0

@[expose] noncomputable def reflectedKernel (p E : ℝ → ℝ) (L x t : ℝ) : ℝ :=
  causalKernel p L (-x) (-t) * E (-t)

theorem continuous_reflectedKernel {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, p s ≠ 0) (hE : Continuous E) (L : ℝ) :
    Continuous (fun z : ℝ × ℝ => reflectedKernel p E L z.1 z.2) := by
  exact ((continuous_causalKernel hp hp0 L).comp
    (continuous_fst.neg.prodMk continuous_snd.neg)).mul (hE.comp continuous_snd.neg)

theorem abs_reflectedKernel_le {p E : ℝ → ℝ} {L x t : ℝ} (hp : 0 < p (-t)) :
    |reflectedKernel p E L x t| ≤ |E (-t)| / (2 * p (-t)) := by
  simpa only [reflectedKernel, abs_mul, abs_of_nonneg (causalKernel_bounds hp).1,
    div_mul_eq_mul_div, one_mul] using
    mul_le_mul_of_nonneg_right (causalKernel_bounds (L := L) (x := -x) hp).2 (abs_nonneg (E (-t)))

theorem reflectedKernel_eq_zero {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 ≤ p s) (L : ℝ) {x t : ℝ} (hxt : x < t) :
    reflectedKernel p E L x t = 0 := by
  simp only [reflectedKernel,
    causalKernel_eq_zero (monotone_action hp hp0 L (neg_le_neg hxt.le)), zero_mul]

end GiantVortex.TerminalWKB
end
