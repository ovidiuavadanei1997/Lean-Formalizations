module

public import GiantVortex.WeightedTailConvergence
public import GiantVortex.UniformTailTruncation
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Finite-order weighted parameter continuity from actual analytic data.

This file uses the proved ordinary WeightedTailConvergence module and the
ordinary sequential criterion in UniformTailTruncation. The only family
inputs are actual orderwise common envelopes and actual local-uniform
convergence along every parameter sequence. The four coordinates are arbitrary
real data, not derivative or physical-profile definitions. The proof derives
one delta for all finitely many orders and both entire closed spatial rays.
This ordinary criterion is not the source UniformTails theorem.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.WeightedParameterCriterion

private theorem pair_difference_tendstoUniformlyOn
    (V : ℕ → ℝ → (Fin 4 → ℝ)) (v : ℝ → (Fin 4 → ℝ))
    (p q : Fin 4) (S : Set ℝ)
    (h : TendstoUniformlyOn V v atTop S) :
    TendstoUniformlyOn
      (fun n y => |V n y p - v y p| + |V n y q - v y q|)
      (fun _ => 0) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards
    [(Metric.tendstoUniformlyOn_iff.mp h) (ε / 2) (by linarith)] with n hn
  intro y hy
  have hd : ‖V n y - v y‖ < ε / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hn y hy
  have hp : |V n y p - v y p| ≤ ‖V n y - v y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (V n y - v y) p
  have hq : |V n y q - v y q| ≤ ‖V n y - v y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (V n y - v y) q
  have hpair : |V n y p - v y p| + |V n y q - v y q| < ε := by
    linarith
  have hnonneg : 0 ≤ |V n y p - v y p| + |V n y q - v y q| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg] using hpair

private theorem pair_difference_bound
    (v w : Fin 4 → ℝ) (p q : Fin 4) (C E : ℝ)
    (hv : |v p| + |v q| ≤ C * E)
    (hw : |w p| + |w q| ≤ C * E) :
    |(|v p - w p| + |v q - w q|)| ≤ (2 * C) * E := by
  have hp : |v p - w p| ≤ |v p| + |w p| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (v p) 0 (w p)
  have hq : |v q - w q| ≤ |v q| + |w q| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (v q) 0 (w q)
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  linarith

/-- Common orderwise Gaussian/exponential envelopes and local-uniform
sequential continuity give one epsilon-delta bound for every order up to k,
both coordinate pairs and both full spatial rays, at each slower positive
weight. No parameter compactness or derivative interpretation is required. -/
theorem exists_delta_finite_order_weighted_pairs
    {A : Type*} [MetricSpace A]
    (J : Set A) (b : A) (hb : b ∈ J)
    (P : A → ℕ → ℝ → (Fin 4 → ℝ)) (k : ℕ) (c : ℝ) (_hc : 0 < c)
    (hB : ∀ j : ℕ, j ≤ k → ∃ Cj : ℝ, 0 < Cj ∧
      (∀ a ∈ J, ∀ y : ℝ, y ≤ -1 →
        |P a j y 0| + |P a j y 1| ≤ Cj * Real.exp (-c * y ^ 2)) ∧
      (∀ a ∈ J, ∀ y : ℝ, 1 ≤ y →
        |P a j y 2| + |P a j y 3| ≤ Cj * Real.exp (-c * y)))
    (hLseq : ∀ u : ℕ → A, (∀ n : ℕ, u n ∈ J) →
      Tendsto u atTop (𝓝 b) → ∀ j : ℕ, j ≤ k → ∀ T : ℝ,
      TendstoUniformlyOn (fun n => P (u n) j) (P b j)
        atTop (Icc (-T) T)) :
    ∀ c' : ℝ, 0 < c' → c' < c → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ J, dist a b < δ →
        ∀ j : ℕ, j ≤ k →
          (∀ y : ℝ, y ≤ 0 → Real.exp (c' * y ^ 2) *
            (|P a j y 0 - P b j y 0| + |P a j y 1 - P b j y 1|) < ε) ∧
          (∀ y : ℝ, 0 ≤ y → Real.exp (c' * y) *
            (|P a j y 2 - P b j y 2| + |P a j y 3 - P b j y 3|) < ε) := by
  intro c' hc' hcc' ε hε
  let L : A → ℕ → ℝ → ℝ := fun a j y =>
    |P a j y 0 - P b j y 0| + |P a j y 1 - P b j y 1|
  let R : A → ℕ → ℝ → ℝ := fun a j y =>
    |P a j y 2 - P b j y 2| + |P a j y 3 - P b j y 3|
  let X := Fin (k + 1) × ({y : ℝ // y ≤ 0} ⊕ {y : ℝ // 0 ≤ y})
  let H : A → X → ℝ := fun a x =>
    match x.2 with
    | .inl y => Real.exp (c' * y.val ^ 2) * L a x.1.val y.val
    | .inr y => Real.exp (c' * y.val) * R a x.1.val y.val
  have hseq : ∀ u : ℕ → A, (∀ n : ℕ, u n ∈ J) →
      Tendsto u atTop (𝓝 b) →
      TendstoUniformly (fun n => H (u n)) (fun _ => 0) atTop := by
    intro u hu hulim
    have horder (j : Fin (k + 1)) :
        TendstoUniformlyOn
          (fun n y => Real.exp (c' * y ^ 2) * L (u n) j.val y)
          (fun _ => 0) atTop (Iic 0) ∧
        TendstoUniformlyOn
          (fun n y => Real.exp (c' * y) * R (u n) j.val y)
          (fun _ => 0) atTop (Ici 0) := by
      have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
      obtain ⟨Cj, hCj, hBL, hBR⟩ := hB j.val hj
      constructor
      · refine WeightedTailConvergence.tendstoUniformlyOn_weighted_left
          (fun n y => L (u n) j.val y) (2 * Cj) c c'
          (by linarith) hc' hcc' ?_ ?_
        · intro T
          simpa only [L] using pair_difference_tendstoUniformlyOn
            (fun n => P (u n) j.val) (P b j.val) 0 1 (Icc (-T) T)
            (hLseq u hu hulim j.val hj T)
        · intro n y hy
          simpa only [L] using pair_difference_bound
            (P (u n) j.val y) (P b j.val y) 0 1 Cj (Real.exp (-c * y ^ 2))
            (hBL (u n) (hu n) y hy) (hBL b hb y hy)
      · refine WeightedTailConvergence.tendstoUniformlyOn_weighted_right
          (fun n y => R (u n) j.val y) (2 * Cj) c c'
          (by linarith) hc' hcc' ?_ ?_
        · intro T
          simpa only [R] using pair_difference_tendstoUniformlyOn
            (fun n => P (u n) j.val) (P b j.val) 2 3 (Icc (-T) T)
            (hLseq u hu hulim j.val hj T)
        · intro n y hy
          simpa only [R] using pair_difference_bound
            (P (u n) j.val y) (P b j.val y) 2 3 Cj (Real.exp (-c * y))
            (hBR (u n) (hu n) y hy) (hBR b hb y hy)
    apply Metric.tendstoUniformly_iff.mpr
    intro η hη
    have hevent : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (k + 1),
        (∀ y ∈ Iic (0 : ℝ), dist (0 : ℝ)
          (Real.exp (c' * y ^ 2) * L (u n) j.val y) < η) ∧
        (∀ y ∈ Ici (0 : ℝ), dist (0 : ℝ)
          (Real.exp (c' * y) * R (u n) j.val y) < η) := by
      apply Filter.eventually_all.mpr
      intro j
      exact ((Metric.tendstoUniformlyOn_iff.mp (horder j).1) η hη).and
        ((Metric.tendstoUniformlyOn_iff.mp (horder j).2) η hη)
    filter_upwards [hevent] with n hn
    rintro ⟨j, yz⟩
    cases yz with
    | inl y => simpa only [H] using (hn j).1 y.val y.property
    | inr y => simpa only [H] using (hn j).2 y.val y.property
  obtain ⟨δ, hδ, hδall⟩ :=
    UniformTailTruncation.exists_delta_uniform_of_sequential_zero J b H hseq ε hε
  refine ⟨δ, hδ, ?_⟩
  intro a ha had j hj
  let jf : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  constructor
  · intro y hy
    have hh := hδall a ha had (jf, Sum.inl ⟨y, hy⟩)
    have habs : |Real.exp (c' * y ^ 2) * L a j y| < ε := by
      simpa only [H, jf] using hh
    simpa only [L] using
      lt_of_le_of_lt (le_abs_self (Real.exp (c' * y ^ 2) * L a j y)) habs
  · intro y hy
    have hh := hδall a ha had (jf, Sum.inr ⟨y, hy⟩)
    have habs : |Real.exp (c' * y) * R a j y| < ε := by
      simpa only [H, jf] using hh
    simpa only [R] using
      lt_of_le_of_lt (le_abs_self (Real.exp (c' * y) * R a j y)) habs

end GiantVortex.WeightedParameterCriterion

end
