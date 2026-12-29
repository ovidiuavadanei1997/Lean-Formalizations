module

public import GiantVortex.FiniteWeberKernelParameterContinuity
public import GiantVortex.FiniteWeberOperatorDifference
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith

/-! Norm continuity of the actual fixed-window terminal operators, derived
from joint coefficient continuity and positivity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.FiniteWeberVolterra

theorem continuous_terminalOperator {A : Type*} [TopologicalSpace A]
    (p E : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hE : Continuous (fun z : A × ℝ => E z.1 z.2)) (hp0 : ∀ a x, 0 < p a x)
    {L M : ℝ} (hLM : L ≤ M) :
    Continuous (fun a => terminalOperator (p := p a) (E := E a) hLM
      (hp.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hE.comp (continuous_const.prodMk continuous_id)).continuousOn (fun x _ => hp0 a x)) := by
  let op : A → (C(Icc L M, ℝ) →L[ℝ] C(Icc L M, ℝ)) := fun a =>
    terminalOperator (p := p a) (E := E a) hLM
      (hp.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hE.comp (continuous_const.prodMk continuous_id)).continuousOn (fun x _ => hp0 a x)
  change Continuous op
  apply continuous_iff_continuousAt.mpr
  intro a₀
  change Tendsto op (𝓝 a₀) (𝓝 (op a₀))
  apply (Metric.tendsto_nhds (u := op) (a := op a₀)).mpr
  intro ε hε
  have hden : 0 < M - L + 1 := by linarith only [hLM]
  have hδ : 0 < ε / (M - L + 1) := div_pos hε hden
  filter_upwards [eventually_kernel_difference_lt p E hp hE
    (fun a x => (hp0 a x).ne') L M a₀ hδ] with a ha
  rw [dist_eq_norm (op a) (op a₀)]
  exact (norm_terminalOperator_sub_le hLM hδ.le
    (hp.comp (continuous_const.prodMk continuous_id)).continuousOn
    (hp.comp (continuous_const.prodMk continuous_id)).continuousOn
    (hE.comp (continuous_const.prodMk continuous_id)).continuousOn
    (hE.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun x _ => hp0 a x) (fun x _ => hp0 a₀ x)
    (fun x hx s hs => (ha x hx s hs).le)).trans_lt (calc
      ε / (M - L + 1) * (M - L) < ε / (M - L + 1) * (M - L + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε hden.ne')

end GiantVortex.FiniteWeberVolterra
end
