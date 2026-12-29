module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-! A fixed Gaussian envelope tends to zero at the negative endpoint. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ProfileCompactness

theorem tendsto_zero_atBot_of_fixed_gaussian_bound
    {f : ℝ → ℝ} {L c C : ℝ} (hc : 0 < c)
    (hf : ∀ t : ℝ, L ≤ t → |f (-t)| ≤ C * Real.exp (-c * t ^ 2)) :
    Tendsto f atBot (𝓝 0) := by
  have hsq : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Function.comp_def,neg_sq] using hp.comp tendsto_neg_atBot_atTop
  have he := Real.tendsto_exp_atBot.comp
    (hsq.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hlim : Tendsto (fun y : ℝ => C * Real.exp (-c * y ^ 2)) atBot (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using he.const_mul C
  apply squeeze_zero_norm' (a := fun y : ℝ => C * Real.exp (-c * y ^ 2)) ?_ hlim
  filter_upwards [eventually_le_atBot (-L)] with y hy
  simpa only [Real.norm_eq_abs,neg_neg,neg_sq] using
    hf (-y) (by simpa only [neg_neg] using neg_le_neg hy)

end GiantVortex.ProfileCompactness
end
