module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-! Ordinary generic analytic tools. Local uniform convergence plus
uniformly small far tails gives genuine uniform convergence. A separate
metric sequential criterion gives one actual epsilon-delta uniform bound.
There is no chosen physical object, source family, rate/estimate producer,
compactness assertion or derivative-convergence premise hidden in a carrier.
The explicit generic convergence/envelope inputs must be produced by consumers.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.UniformTailTruncation

/-- Uniform tail smallness and convergence on every finite rho-window imply
uniform convergence on the entire domain. X can include finite derivative
indices and either spatial half-line without changing witness order. -/
theorem tendstoUniformly_zero_of_windows_and_tails
    {X : Type*} (rho : X → ℝ) (F : ℕ → X → ℝ)
    (hlocal : ∀ R : ℝ, TendstoUniformlyOn F (fun _ => 0) atTop
      {x | |rho x| ≤ R})
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ n : ℕ, ∀ x : X, R ≤ |rho x| → |F n x| < ε) :
    TendstoUniformly F (fun _ => 0) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨R, _hR, hRtail⟩ := htail ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hlocal R)) ε hε] with n hn
  intro x
  by_cases hx : |rho x| ≤ R
  · exact hn x hx
  · have hh := hRtail n x (le_of_lt (lt_of_not_ge hx))
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hh

/-- Actual uniform convergence along every J-valued sequence approaching b
produces one delta controlling the whole X-domain. No nonemptiness of J,
compactness of X, bounded supremum, or individual point-dependent delta is
an extra premise. The proof constructs a counterexample sequence if needed. -/
theorem exists_delta_uniform_of_sequential_zero
    {A X : Type*} [MetricSpace A] (J : Set A) (b : A) (H : A → X → ℝ)
    (hseq : ∀ u : ℕ → A, (∀ n, u n ∈ J) → Tendsto u atTop (𝓝 b) →
      TendstoUniformly (fun n => H (u n)) (fun _ => 0) atTop) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ b' ∈ J, dist b' b < δ → ∀ x : X, |H b' x| < ε := by
  classical
  intro ε hε
  by_contra h
  push Not at h
  have hc (n : ℕ) : ∃ z : A, z ∈ J ∧
      dist z b < 1 / ((n : ℝ) + 1) ∧ ∃ x : X, ε ≤ |H z x| := by
    exact h (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu hd x hx using hc
  have hulim : Tendsto u atTop (𝓝 b) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hevent := Metric.tendstoUniformly_iff.mp (hseq u hu hulim) ε hε
  obtain ⟨n, hn⟩ := hevent.exists
  have hsmall : |H (u n) (x n)| < ε := by
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hn (x n)
  exact (not_lt_of_ge (hx n)) hsmall

end GiantVortex.UniformTailTruncation

end
