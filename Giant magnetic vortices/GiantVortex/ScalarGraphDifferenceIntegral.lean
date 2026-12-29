module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! A square-integral bound for the difference of two genuine scalar L² graphs. -/

public section
open MeasureTheory
namespace GiantVortex.IntervalCalculus

theorem scalar_graph_difference_integral_le {f f₂ g g₂ : ℝ → ℝ} {μ : Measure ℝ}
    (hf : MemLp f 2 μ) (hf₂ : MemLp f₂ 2 μ) (hg : MemLp g 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    MemLp (fun x => f x - g x) 2 μ ∧ MemLp (fun x => f₂ x - g₂ x) 2 μ ∧
      (∫ x, (f x - g x) ^ 2 + (f₂ x - g₂ x) ^ 2 ∂μ) ≤
        2 * (∫ x, f x ^ 2 + f₂ x ^ 2 ∂μ) + 2 * (∫ x, g x ^ 2 + g₂ x ^ 2 ∂μ) := by
  have hd : MemLp (fun x => f x - g x) 2 μ := by simpa only [Pi.sub_def] using hf.sub hg
  have hd₂ : MemLp (fun x => f₂ x - g₂ x) 2 μ := by simpa only [Pi.sub_def] using hf₂.sub hg₂
  have hfi : Integrable (fun x => f x ^ 2 + f₂ x ^ 2) μ := by
    simpa only [Pi.add_def] using hf.integrable_sq.add hf₂.integrable_sq
  have hgi : Integrable (fun x => g x ^ 2 + g₂ x ^ 2) μ := by
    simpa only [Pi.add_def] using hg.integrable_sq.add hg₂.integrable_sq
  have hdi : Integrable (fun x => (f x - g x) ^ 2 + (f₂ x - g₂ x) ^ 2) μ := by
    simpa only [Pi.add_def] using hd.integrable_sq.add hd₂.integrable_sq
  have hbound : ∀ x, (f x - g x) ^ 2 + (f₂ x - g₂ x) ^ 2 ≤
      2 * (f x ^ 2 + f₂ x ^ 2) + 2 * (g x ^ 2 + g₂ x ^ 2) := by
    intro x
    nlinarith only [sq_nonneg (f x + g x), sq_nonneg (f₂ x + g₂ x)]
  have h := integral_mono hdi ((hfi.const_mul 2).add (hgi.const_mul 2))
    (by simpa only [Pi.add_def, Pi.le_def] using hbound)
  exact ⟨hd, hd₂, by
    simpa only [Pi.add_def, integral_add (hfi.const_mul 2) (hgi.const_mul 2),
      integral_const_mul] using h⟩

end GiantVortex.IntervalCalculus
end
