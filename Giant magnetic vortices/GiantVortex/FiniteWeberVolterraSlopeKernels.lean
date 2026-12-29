module

public import GiantVortex.FiniteWeberVolterraDerivatives
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory Real
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

@[expose] noncomputable def terminalSlopeKernel (p : ℝ → ℝ) (a x s : ℝ) : ℝ :=
  exp (-2 * (action p a s - action p a x)) / (2 * p s)

@[expose] noncomputable def initialSlopeKernel (p : ℝ → ℝ) (a x s : ℝ) : ℝ :=
  exp (-2 * (action p a x - action p a s)) / (2 * p s)

theorem exponential_slopeKernel_bounds {z P : ℝ} (hz : 0 ≤ z) (hP : 0 < P) :
    0 ≤ exp (-2 * z) / (2 * P) ∧ exp (-2 * z) / (2 * P) ≤ 1 / (2 * P) := by
  exact ⟨div_nonneg (exp_pos _).le (mul_pos zero_lt_two hP).le,
    div_le_div_of_nonneg_right
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hz))
      (mul_pos zero_lt_two hP).le⟩

theorem terminalSlopeKernel_bounds {p : ℝ → ℝ} {a x s : ℝ}
    (hS : action p a x ≤ action p a s) (hp : 0 < p s) :
    0 ≤ terminalSlopeKernel p a x s ∧ terminalSlopeKernel p a x s ≤ 1 / (2 * p s) := by
  exact exponential_slopeKernel_bounds (sub_nonneg.mpr hS) hp

theorem initialSlopeKernel_bounds {p : ℝ → ℝ} {a x s : ℝ}
    (hS : action p a s ≤ action p a x) (hp : 0 < p s) :
    0 ≤ initialSlopeKernel p a x s ∧ initialSlopeKernel p a x s ≤ 1 / (2 * p s) := by
  exact exponential_slopeKernel_bounds (sub_nonneg.mpr hS) hp

theorem terminalSlopeKernel_factorization (p : ℝ → ℝ) (a x s : ℝ) :
    terminalSlopeKernel p a x s = exp (2 * action p a x) * (exp (-2 * action p a s) / (2 * p s)) := by
  have he : -2 * (action p a s - action p a x) = (2 * action p a x) + (-2 * action p a s) := by ring
  rw [terminalSlopeKernel, he, exp_add]
  ring

theorem initialSlopeKernel_factorization (p : ℝ → ℝ) (a x s : ℝ) :
    initialSlopeKernel p a x s = exp (-2 * action p a x) * (exp (2 * action p a s) / (2 * p s)) := by
  have he : -2 * (action p a x - action p a s) = (-2 * action p a x) + (2 * action p a s) := by ring
  rw [initialSlopeKernel, he, exp_add]
  ring

theorem terminalSlope_eq_integral (p E f : ℝ → ℝ) (a b x : ℝ) :
    terminalSlope p E f a b x = -(2 * p x) *
      ∫ s in x..b, terminalSlopeKernel p a x s * E s * f s := by
  rw [terminalSlope, mul_assoc, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun z : ℝ => -(2 * p x) * z)
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [terminalSlopeKernel_factorization]
  dsimp only [weightedDensity, density]
  ring

theorem initialSlope_eq_integral (p E f : ℝ → ℝ) (a x : ℝ) :
    initialSlope p E f a x = (2 * p x) *
      ∫ s in a..x, initialSlopeKernel p a x s * E s * f s := by
  rw [initialSlope, mul_assoc, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun z : ℝ => (2 * p x) * z)
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [initialSlopeKernel_factorization]
  dsimp only [weightedDensity, density]
  ring

end GiantVortex.FiniteWeberVolterra

end
