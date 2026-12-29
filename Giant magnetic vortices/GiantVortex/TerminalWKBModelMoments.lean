module

public import GiantVortex.TerminalWKBModelDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Tactic.Ring

/-! Every polynomial moment of the decaying WKB model, and of a normalized
solution, tends to zero. Only the actual momentum lower bound is used. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.TerminalWKB

theorem model_moment_tendsto_zero {p : ℝ → ℝ} {L m : ℝ} (hm : 0 < m)
    (hp : ContinuousOn p (Ici L)) (hbound : ∀ t ∈ Ici L, m ≤ p t) (k : ℕ) :
    Tendsto (fun x => x ^ k * FiniteWeber.model p L (-1) 1 x) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => x ^ k * exp (-m * x)) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) m hm
  refine squeeze_zero'
    ((eventually_ge_atTop (max L 0)).mono (fun x hx =>
      mul_nonneg (pow_nonneg ((le_max_right _ _).trans hx) k)
        (model_exponential_bound hm hp hbound ((le_max_left _ _).trans hx)).1))
    ((eventually_ge_atTop (max L 0)).mono (fun x hx => ?_))
    (by simpa only [mul_zero] using he.const_mul ((sqrt m)⁻¹ * exp (m * L)))
  exact calc
    x ^ k * FiniteWeber.model p L (-1) 1 x ≤ x ^ k * ((sqrt m)⁻¹ * exp (-m * (x - L))) :=
      mul_le_mul_of_nonneg_left (model_exponential_bound hm hp hbound ((le_max_left _ _).trans hx)).2
        (pow_nonneg ((le_max_right _ _).trans hx) k)
    _ = ((sqrt m)⁻¹ * exp (m * L)) * (x ^ k * exp (-m * x)) := by
      rw [show -m * (x - L) = -m * x + m * L by ring, exp_add]
      ring

theorem normalized_solution_moment_tendsto_zero {p u : ℝ → ℝ} {L m : ℝ} (hm : 0 < m)
    (hp : ContinuousOn p (Ici L)) (hbound : ∀ t ∈ Ici L, m ≤ p t)
    (hu : Tendsto (fun x => u x / FiniteWeber.model p L (-1) 1 x) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun x => x ^ k * u x) atTop (𝓝 0) := by
  refine (show Tendsto (fun x => (x ^ k * FiniteWeber.model p L (-1) 1 x) *
      (u x / FiniteWeber.model p L (-1) 1 x)) atTop (𝓝 0) by
    simpa only [zero_mul] using (model_moment_tendsto_zero hm hp hbound k).mul hu).congr'
      ((eventually_ge_atTop L).mono (fun x hx => ?_))
  exact calc
    _ = x ^ k * (FiniteWeber.model p L (-1) 1 x * u x / FiniteWeber.model p L (-1) 1 x) := by ring
    _ = x ^ k * u x := congrArg (fun z : ℝ => x ^ k * z)
      (mul_div_cancel_left₀ (u x) (FiniteWeberModelKernel.model_pos zero_lt_one
        (hm.trans_le (hbound x hx))).ne')

end GiantVortex.TerminalWKB
end
