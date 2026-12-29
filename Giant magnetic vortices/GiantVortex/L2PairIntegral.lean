module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Scalar L² norm conversion and a two-component graph-norm estimate. -/

public section
open MeasureTheory
namespace GiantVortex.IntervalCalculus

theorem eLpNorm_two_toReal_sq {f : ℝ → ℝ} {μ : Measure ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, inv_eq_one_div,
    ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f x))

theorem eLpNorm_pair_lt_of_integral_sq_lt {f g : ℝ → ℝ} {μ : Measure ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {ε : ℝ} (hε : 0 < ε)
    (hi : (∫ x, f x ^ 2 + g x ^ 2 ∂μ) < ε ^ 2 / 2) :
    (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal < ε := by
  rw [integral_add hf.integrable_sq hg.integrable_sq] at hi
  rw [← eLpNorm_two_toReal_sq hf, ← eLpNorm_two_toReal_sq hg] at hi
  exact (sq_lt_sq₀ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hε.le).mp (by
    nlinarith only [hi, sq_nonneg ((eLpNorm f 2 μ).toReal - (eLpNorm g 2 μ).toReal)])

end GiantVortex.IntervalCalculus
end
