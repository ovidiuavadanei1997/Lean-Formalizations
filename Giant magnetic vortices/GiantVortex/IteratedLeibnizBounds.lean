module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped BigOperators ContDiff

namespace GiantVortex.IteratedLeibnizBounds

/-- Common bounds on all derivatives through k give the exact binomial
product constant2^k, assuming only actual local C^k regularity. -/
theorem abs_iteratedDeriv_mul_le {k : ℕ} {y : ℝ} {f g : ℝ → ℝ} {A B : ℝ}
    (hf : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g y)
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfbound : ∀ j : ℕ, j ≤ k → |iteratedDeriv j f y| ≤ A)
    (hgbound : ∀ j : ℕ, j ≤ k → |iteratedDeriv j g y| ≤ B) :
    |iteratedDeriv k (fun t => f t * g t) y| ≤ (2 : ℝ) ^ k * A * B := by
  have hchoose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sum_range_choose k)
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hh
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    |∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (k - i) g y| ≤
        ∑ i ∈ Finset.range (k + 1),
          |(k.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (k - i) g y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k.choose i))]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hfbound i hik) (Nat.cast_nonneg (k.choose i)))
        (hgbound (k - i) (Nat.sub_le k i)) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg (k.choose i)) hA)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = (2 : ℝ) ^ k * A * B := by rw [hchoose]

/-- A common exponential envelope on one factor survives the Leibniz
estimate with exactly the same rate; polynomial powers simply add. -/
theorem abs_iteratedDeriv_mul_le_envelope
    {k N M : ℕ} {y : ℝ} {f g : ℝ → ℝ} {p E A B : ℝ}
    (hf : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g y)
    (hp : 1 ≤ p) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfbound : ∀ j : ℕ, j ≤ k → |iteratedDeriv j f y| ≤ A * p ^ N * E)
    (hgbound : ∀ j : ℕ, j ≤ k → |iteratedDeriv j g y| ≤ B * p ^ M) :
    |iteratedDeriv k (fun t => f t * g t) y| ≤
      (2 : ℝ) ^ k * A * B * p ^ (N + M) * E := by
  have hp0 : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 1).trans hp
  have hAf : 0 ≤ A * p ^ N * E :=
    mul_nonneg (mul_nonneg hA (pow_nonneg hp0 N)) hE
  have hBg : 0 ≤ B * p ^ M := mul_nonneg hB (pow_nonneg hp0 M)
  calc
    |iteratedDeriv k (fun t => f t * g t) y| ≤
        (2 : ℝ) ^ k * (A * p ^ N * E) * (B * p ^ M) :=
      abs_iteratedDeriv_mul_le hf hg hAf hBg hfbound hgbound
    _ = (2 : ℝ) ^ k * A * B * p ^ (N + M) * E := by
      rw [pow_add]
      ring

/-- Three factors admit the safe common constant4^k. Intermediate product
bounds are proved for every derivative order from the actual two-factor
lemma and actual lower-order C^j regularity. -/
theorem abs_iteratedDeriv_mul_three_le
    {k : ℕ} {y : ℝ} {f g h : ℝ → ℝ} {A B C : ℝ}
    (hf : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g y)
    (hh : ContDiffAt ℝ k h y) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hfbound : ∀ j : ℕ, j ≤ k → |iteratedDeriv j f y| ≤ A)
    (hgbound : ∀ j : ℕ, j ≤ k → |iteratedDeriv j g y| ≤ B)
    (hhbound : ∀ j : ℕ, j ≤ k → |iteratedDeriv j h y| ≤ C) :
    |iteratedDeriv k (fun t => f t * g t * h t) y| ≤ (4 : ℝ) ^ k * A * B * C := by
  have hAB : 0 ≤ (2 : ℝ) ^ k * A * B := by positivity
  have hfgbound : ∀ j : ℕ, j ≤ k →
      |iteratedDeriv j (fun t => f t * g t) y| ≤ (2 : ℝ) ^ k * A * B := by
    intro j hj
    have hjcast : (j : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hj
    have hprod := abs_iteratedDeriv_mul_le (hf.of_le hjcast) (hg.of_le hjcast) hA hB
      (fun i hi => hfbound i (hi.trans hj)) (fun i hi => hgbound i (hi.trans hj))
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    exact hprod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow hA) hB)
  calc
    |iteratedDeriv k (fun t => f t * g t * h t) y| ≤
        (2 : ℝ) ^ k * ((2 : ℝ) ^ k * A * B) * C :=
      abs_iteratedDeriv_mul_le (hf.mul hg) hh hAB hC hfgbound hhbound
    _ = (4 : ℝ) ^ k * A * B * C := by
      calc
        _ = ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * A * B * C := by ring
        _ = _ := by rw [← mul_pow]; norm_num

end GiantVortex.IteratedLeibnizBounds

end
