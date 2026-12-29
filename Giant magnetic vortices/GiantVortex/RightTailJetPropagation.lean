module

public import GiantVortex.IteratedLeibnizBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped ContDiff

namespace GiantVortex.RightTailJetPropagation

/-- Separate positive constants for each order give a common positive constant
for any finite initial segment, without changing the weight. -/
theorem exists_uniform_finite_bound {I : Type*} (F : I → ℕ → ℝ → ℝ)
    (weight : I → ℝ → ℝ) (Y : ℝ)
    (hweight : ∀ i y, 0 ≤ weight i y)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |F i k y| ≤ C * weight i y) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y, ∀ j ≤ k,
      |F i j y| ≤ C * weight i y := by
  intro k
  induction k with
  | zero =>
    obtain ⟨C, hC, hb⟩ := hbound 0
    refine ⟨C, hC, ?_⟩
    intro i y hy j hj
    have : j = 0 := by omega
    subst j
    exact hb i y hy
  | succ k ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨D, hD, hd⟩ := hbound (k + 1)
    refine ⟨C + D, add_pos hC hD, ?_⟩
    intro i y hy j hj
    by_cases hjk : j ≤ k
    · exact (hb i y hy j hjk).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hD]) (hweight i y))
    · have : j = k + 1 := by omega
      subst j
      exact (hd i y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hC]) (hweight i y))

/-- A smooth scalar second-order equation propagates a common exponential
value/velocity bound to all orders. Coefficient jets need only uniform bounds;
forcing jets carry the same actual parameter-dependent exponential weight. -/
theorem exists_uniform_iterated_bound_of_second_order_equation {I : Type*}
    (x a r : I → ℝ → ℝ) (rate : I → ℝ) (Y : ℝ)
    (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hode : ∀ i, deriv (deriv (x i)) = fun y => a i y * x i y + r i y)
    (hcoeff : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv k (a i) y| ≤ A)
    (hforcing : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv k (r i) y| ≤ B * Real.exp (-rate i * y))
    (hbase : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |x i y| + |deriv (x i) y| ≤ C * Real.exp (-rate i * y)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv k (x i) y| ≤ C * Real.exp (-rate i * y) := by
  obtain ⟨C0, hC0, hbase⟩ := hbase
  have hcoeffFinite := exists_uniform_finite_bound
    (fun i k y => iteratedDeriv k (a i) y) (fun _ _ => (1 : ℝ)) Y
    (fun _ _ => by norm_num) (by simpa only [mul_one] using hcoeff)
  have hsmall (k : ℕ) (hk : k ≤ 1) :
      ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y, ∀ j ≤ k,
        |iteratedDeriv j (x i) y| ≤ C * Real.exp (-rate i * y) := by
    refine ⟨C0, hC0, ?_⟩
    intro i y hy j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hj.trans hk) with rfl | rfl
    · rw [iteratedDeriv_zero]
      linarith only [hbase i y hy, abs_nonneg (deriv (x i) y)]
    · rw [iteratedDeriv_one]
      linarith only [hbase i y hy, abs_nonneg (x i y)]
  have hstrong : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y, ∀ j ≤ k,
      |iteratedDeriv j (x i) y| ≤ C * Real.exp (-rate i * y) := by
    intro k
    induction k with
    | zero => exact hsmall 0 (by omega)
    | succ k ih =>
      cases k with
      | zero => exact hsmall 1 le_rfl
      | succ n =>
        obtain ⟨C, hC, hb⟩ := ih
        obtain ⟨A, hA, hca⟩ := hcoeffFinite n
        obtain ⟨B, hB, hfr⟩ := hforcing n
        let D : ℝ := (2 : ℝ) ^ n * A * C + B
        have hD : 0 < D := by dsimp only [D]; positivity
        refine ⟨C + D, add_pos hC hD, ?_⟩
        intro i y hy j hj
        by_cases hjold : j ≤ n + 1
        · exact (hb i y hy j hjold).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.exp_pos _).le)
        · have hjnew : j = n + 2 := by omega
          subst j
          have hprod := IteratedLeibnizBounds.abs_iteratedDeriv_mul_le
            (k := n) (y := y)
            ((contDiff_infty.mp (ha i) n).contDiffAt)
            ((contDiff_infty.mp (hx i) n).contDiffAt)
            hA.le (mul_nonneg hC.le (Real.exp_pos _).le)
            (fun l hl => by simpa only [mul_one] using hca i y hy l hl)
            (fun l hl => hb i y hy l (hl.trans (Nat.le_succ n)))
          have heq : iteratedDeriv (n + 2) (x i) y =
              iteratedDeriv n (fun t => a i t * x i t) y +
                iteratedDeriv n (r i) y := by
            rw [show n + 2 = (n + 1) + 1 by omega,
              iteratedDeriv_succ', iteratedDeriv_succ', hode i]
            exact iteratedDeriv_fun_add
              ((contDiff_infty.mp ((ha i).mul (hx i)) n).contDiffAt)
              ((contDiff_infty.mp (hr i) n).contDiffAt)
          have hnew : |iteratedDeriv (n + 2) (x i) y| ≤
              D * Real.exp (-rate i * y) := by
            rw [heq]
            calc
              _ ≤ |iteratedDeriv n (fun t => a i t * x i t) y| +
                  |iteratedDeriv n (r i) y| := abs_add_le _ _
              _ ≤ (2 : ℝ) ^ n * A * (C * Real.exp (-rate i * y)) +
                  B * Real.exp (-rate i * y) := add_le_add hprod (hfr i y hy)
              _ = D * Real.exp (-rate i * y) := by dsimp only [D]; ring
          exact hnew.trans
            (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.exp_pos _).le)
  intro k
  obtain ⟨C, hC, hb⟩ := hstrong k
  exact ⟨C, hC, fun i y hy => hb i y hy k le_rfl⟩

end GiantVortex.RightTailJetPropagation

end
