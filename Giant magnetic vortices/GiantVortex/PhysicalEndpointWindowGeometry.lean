module

public import GiantVortex.LogarithmicWindowGeometry
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! The endpoint window and its Gaussian tail are admissible for every fixed positive logarithmic coefficient. -/

public section
open Filter
open scoped Topology
namespace GiantVortex

theorem physical_endpoint_window_eventually (C c K A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop,
      2 < R ∧ K < A * Real.sqrt (Real.log R) ∧
      2 * (A * Real.sqrt (Real.log R)) < R - 1 ∧
      C * Real.exp (-c * (A * Real.sqrt (Real.log R)) ^ 2) ≤ 1 ∧ C ^ 2 ≤ R := by
  have hsq : Tendsto (fun R : ℝ => (A * Real.sqrt (Real.log R)) ^ 2) atTop atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (sqrt_log_tendsto_atTop.const_mul_atTop hA)
  have he : Tendsto (fun R : ℝ => C * Real.exp (-c * (A * Real.sqrt (Real.log R)) ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (hsq.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C
  filter_upwards [logarithmic_window_eventually A K hA,
    he.eventually_lt_const zero_lt_one, eventually_ge_atTop (C ^ 2)] with R hg he hC
  exact ⟨hg.1, hg.2.1, by linarith only [hg.1, hg.2.2], he.le, hC⟩

end GiantVortex
end
