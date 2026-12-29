module

public import GiantVortex.FiniteWeberModels
import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Decay of the literal WKB model from a positive lower bound on its momentum. -/

public section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GiantVortex.TerminalWKB

theorem action_linear_lower {p : ℝ → ℝ} {L m x : ℝ}
    (hp : ContinuousOn p (Ici L)) (hbound : ∀ t ∈ Ici L, m ≤ p t) (hx : L ≤ x) :
    m * (x - L) ≤ FiniteWeber.action p L x := by
  exact calc
    m * (x - L) = ∫ t : ℝ in L..x, m := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ t : ℝ in L..x, p t := intervalIntegral.integral_mono_on hx intervalIntegrable_const
      ((hp.mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hx) (fun t ht => hbound t ht.1)

theorem model_exponential_bound {p : ℝ → ℝ} {L m x : ℝ} (hm : 0 < m)
    (hp : ContinuousOn p (Ici L)) (hbound : ∀ t ∈ Ici L, m ≤ p t) (hx : L ≤ x) :
    0 ≤ FiniteWeber.model p L (-1) 1 x ∧
      FiniteWeber.model p L (-1) 1 x ≤ (sqrt m)⁻¹ * exp (-m * (x - L)) := by
  exact ⟨(FiniteWeberModelKernel.model_pos zero_lt_one (hm.trans_le (hbound x hx))).le,
    by simpa only [FiniteWeber.model, one_mul, neg_one_mul] using
      (mul_le_mul
        (show (sqrt (p x))⁻¹ ≤ (sqrt m)⁻¹ by
          simpa only [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr hm)
            (sqrt_le_sqrt (hbound x hx)))
        (Real.exp_le_exp.mpr (show -FiniteWeber.action p L x ≤ -m * (x - L) by
          simpa only [neg_mul] using neg_le_neg (action_linear_lower hp hbound hx)))
        (exp_pos _).le (inv_nonneg.mpr (sqrt_nonneg m)))⟩

theorem model_tendsto_zero {p : ℝ → ℝ} {L m : ℝ} (hm : 0 < m)
    (hp : ContinuousOn p (Ici L)) (hbound : ∀ t ∈ Ici L, m ≤ p t) :
    Tendsto (FiniteWeber.model p L (-1) 1) atTop (𝓝 0) := by
  exact
    let hx : Tendsto (fun x : ℝ => x - L) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-L) tendsto_id
    let he : Tendsto (fun x : ℝ => (sqrt m)⁻¹ * exp (-m * (x - L))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (neg_neg_of_pos hm))).const_mul (sqrt m)⁻¹
    squeeze_zero' ((eventually_ge_atTop L).mono (fun x hx => (model_exponential_bound hm hp hbound hx).1))
      ((eventually_ge_atTop L).mono (fun x hx => (model_exponential_bound hm hp hbound hx).2)) he

end GiantVortex.TerminalWKB
end
