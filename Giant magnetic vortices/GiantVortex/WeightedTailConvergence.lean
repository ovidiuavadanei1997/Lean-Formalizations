module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Set Filter
open scoped Topology

namespace GiantVortex.WeightedTailConvergence

private theorem exists_exponential_cutoff (C d ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ C * Real.exp (-d * R) < ε := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd))
  have hlim : Tendsto (fun R : ℝ => C * Real.exp (-d * R)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using he.const_mul C
  obtain ⟨R, hsmall, hR⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (1 : ℝ))).exists
  exact ⟨R, hR, hsmall⟩

/-- A common Gaussian envelope on the left, together with local uniform
convergence to zero, gives genuine weighted uniform convergence on the whole
closed left half-line at every positive rate strictly below the given rate.
The cutoff and eventual index are uniform in every spatial point. -/
theorem tendstoUniformlyOn_weighted_left
    (F : ℕ → ℝ → ℝ) (C c c' : ℝ)
    (hC : 0 ≤ C) (hc' : 0 < c') (hcc' : c' < c)
    (hLocal : ∀ T : ℝ,
      TendstoUniformlyOn F (fun _ => 0) atTop (Icc (-T) T))
    (hB : ∀ n : ℕ, ∀ y : ℝ, y ≤ -1 →
      |F n y| ≤ C * Real.exp (-c * y ^ 2)) :
    TendstoUniformlyOn (fun n y => Real.exp (c' * y ^ 2) * F n y)
      (fun _ => 0) atTop (Iic 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hgap : 0 < c - c' := sub_pos.mpr hcc'
  obtain ⟨R, hR, hsmall⟩ := exists_exponential_cutoff C (c - c') ε hgap hε
  have hR0 : 0 ≤ R := by linarith
  have hM : 0 < Real.exp (c' * R ^ 2) := Real.exp_pos _
  filter_upwards
    [(Metric.tendstoUniformlyOn_iff.mp (hLocal R))
      (ε / Real.exp (c' * R ^ 2)) (div_pos hε hM)] with n hn
  intro y hy
  have hy0 : y ≤ 0 := hy
  by_cases hyfar : y ≤ -R
  · have hy1 : y ≤ -1 := by linarith
    have hprod : 0 ≤ (-y) * (-y - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hysq : R ≤ y ^ 2 := by nlinarith
    have hexp : Real.exp (-(c - c') * y ^ 2) ≤
        Real.exp (-(c - c') * R) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hysq (by linarith)
    have hfar : |Real.exp (c' * y ^ 2) * F n y| < ε := by
      calc
        |Real.exp (c' * y ^ 2) * F n y| =
            Real.exp (c' * y ^ 2) * |F n y| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (c' * y ^ 2) * (C * Real.exp (-c * y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hB n y hy1) (Real.exp_pos _).le
        _ = C * (Real.exp (c' * y ^ 2) * Real.exp (-c * y ^ 2)) := by ring
        _ = C * Real.exp (c' * y ^ 2 + -c * y ^ 2) := by
          rw [Real.exp_add]
        _ = C * Real.exp (-(c - c') * y ^ 2) := by
          rw [show c' * y ^ 2 + -c * y ^ 2 = -(c - c') * y ^ 2 by ring]
        _ ≤ C * Real.exp (-(c - c') * R) :=
          mul_le_mul_of_nonneg_left hexp hC
        _ < ε := hsmall
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hfar
  · have hymem : y ∈ Icc (-R) R :=
      ⟨(lt_of_not_ge hyfar).le, hy0.trans hR0⟩
    have hFn : |F n y| < ε / Real.exp (c' * R ^ 2) := by
      simpa only [Real.dist_eq, zero_sub, abs_neg] using hn y hymem
    have hcompact : Real.exp (c' * R ^ 2) * |F n y| < ε := by
      simpa only [mul_comm] using (lt_div_iff₀ hM).mp hFn
    have hprod : 0 ≤ (R + y) * (R - y) :=
      mul_nonneg (by linarith [hymem.1]) (by linarith)
    have hysq : y ^ 2 ≤ R ^ 2 := by nlinarith
    have hweight : Real.exp (c' * y ^ 2) ≤ Real.exp (c' * R ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hysq hc'.le)
    have hmiddle : |Real.exp (c' * y ^ 2) * F n y| < ε := by
      calc
        |Real.exp (c' * y ^ 2) * F n y| =
            Real.exp (c' * y ^ 2) * |F n y| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (c' * R ^ 2) * |F n y| :=
          mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
        _ < ε := hcompact
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hmiddle

/-- A common exponential envelope on the right, together with local uniform
convergence to zero, gives genuine weighted uniform convergence on the whole
closed right half-line at every positive rate strictly below the given rate.
The cutoff and eventual index are uniform in every spatial point. -/
theorem tendstoUniformlyOn_weighted_right
    (F : ℕ → ℝ → ℝ) (C c c' : ℝ)
    (hC : 0 ≤ C) (hc' : 0 < c') (hcc' : c' < c)
    (hLocal : ∀ T : ℝ,
      TendstoUniformlyOn F (fun _ => 0) atTop (Icc (-T) T))
    (hB : ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y →
      |F n y| ≤ C * Real.exp (-c * y)) :
    TendstoUniformlyOn (fun n y => Real.exp (c' * y) * F n y)
      (fun _ => 0) atTop (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hgap : 0 < c - c' := sub_pos.mpr hcc'
  obtain ⟨R, hR, hsmall⟩ := exists_exponential_cutoff C (c - c') ε hgap hε
  have hR0 : 0 ≤ R := by linarith
  have hM : 0 < Real.exp (c' * R) := Real.exp_pos _
  filter_upwards
    [(Metric.tendstoUniformlyOn_iff.mp (hLocal R))
      (ε / Real.exp (c' * R)) (div_pos hε hM)] with n hn
  intro y hy
  have hy0 : 0 ≤ y := hy
  by_cases hyfar : R ≤ y
  · have hy1 : 1 ≤ y := hR.trans hyfar
    have hexp : Real.exp (-(c - c') * y) ≤
        Real.exp (-(c - c') * R) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hyfar (by linarith)
    have hfar : |Real.exp (c' * y) * F n y| < ε := by
      calc
        |Real.exp (c' * y) * F n y| = Real.exp (c' * y) * |F n y| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (c' * y) * (C * Real.exp (-c * y)) :=
          mul_le_mul_of_nonneg_left (hB n y hy1) (Real.exp_pos _).le
        _ = C * (Real.exp (c' * y) * Real.exp (-c * y)) := by ring
        _ = C * Real.exp (c' * y + -c * y) := by rw [Real.exp_add]
        _ = C * Real.exp (-(c - c') * y) := by
          rw [show c' * y + -c * y = -(c - c') * y by ring]
        _ ≤ C * Real.exp (-(c - c') * R) :=
          mul_le_mul_of_nonneg_left hexp hC
        _ < ε := hsmall
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hfar
  · have hymem : y ∈ Icc (-R) R :=
      ⟨(neg_nonpos.mpr hR0).trans hy0, (lt_of_not_ge hyfar).le⟩
    have hFn : |F n y| < ε / Real.exp (c' * R) := by
      simpa only [Real.dist_eq, zero_sub, abs_neg] using hn y hymem
    have hcompact : Real.exp (c' * R) * |F n y| < ε := by
      simpa only [mul_comm] using (lt_div_iff₀ hM).mp hFn
    have hweight : Real.exp (c' * y) ≤ Real.exp (c' * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hymem.2 hc'.le)
    have hmiddle : |Real.exp (c' * y) * F n y| < ε := by
      calc
        |Real.exp (c' * y) * F n y| = Real.exp (c' * y) * |F n y| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (c' * R) * |F n y| :=
          mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
        _ < ε := hcompact
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hmiddle

end GiantVortex.WeightedTailConvergence

end
