module

public import GiantVortex.RightTailJetPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped ContDiff

namespace GiantVortex.RightTailJetBounds

/-- Every differentiated product retains the sum of the two exponential
rates, uniformly over an arbitrary family. -/
theorem exists_uniform_product_bound {I : Type*}
    (f g : I → ℝ → ℝ) (p q : I → ℝ) (Y : ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ C * Real.exp (-p i * y))
    (hgb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (g i) y| ≤ C * Real.exp (-q i * y)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun t => f i t * g i t) y| ≤
        C * Real.exp (-(p i + q i) * y) := by
  have hfiniteF := RightTailJetPropagation.exists_uniform_finite_bound
    (fun i j y => iteratedDeriv j (f i) y) (fun i y => Real.exp (-p i * y)) Y
    (fun _ _ => (Real.exp_pos _).le) hfb
  have hfiniteG := RightTailJetPropagation.exists_uniform_finite_bound
    (fun i j y => iteratedDeriv j (g i) y) (fun i y => Real.exp (-q i * y)) Y
    (fun _ _ => (Real.exp_pos _).le) hgb
  intro j
  obtain ⟨A, hA, ha⟩ := hfiniteF j
  obtain ⟨B, hB, hb⟩ := hfiniteG j
  refine ⟨(2 : ℝ) ^ j * A * B, by positivity, ?_⟩
  intro i y hy
  have hprod := IteratedLeibnizBounds.abs_iteratedDeriv_mul_le
    ((contDiff_infty.mp (hf i) j).contDiffAt)
    ((contDiff_infty.mp (hg i) j).contDiffAt)
    (mul_nonneg hA.le (Real.exp_pos _).le) (mul_nonneg hB.le (Real.exp_pos _).le)
    (fun l hl => ha i y hy l hl) (fun l hl => hb i y hy l hl)
  calc
    _ ≤ (2 : ℝ) ^ j * (A * Real.exp (-p i * y)) *
        (B * Real.exp (-q i * y)) := hprod
    _ = ((2 : ℝ) ^ j * A * B) * Real.exp (-(p i + q i) * y) := by
      calc
        _ = ((2 : ℝ) ^ j * A * B) *
            (Real.exp (-p i * y) * Real.exp (-q i * y)) := by ring
        _ = _ := by rw [← Real.exp_add];congr 2;ring

/-- Exponential upper bounds can be weakened on one common nonnegative ray. -/
theorem exists_uniform_bound_of_rate_le {I : Type*}
    (f : I → ℝ → ℝ) (p q : I → ℝ) (Y : ℝ)
    (hY : 0 ≤ Y) (hqp : ∀ i, q i ≤ p i)
    (hbound : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ C * Real.exp (-p i * y)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ C * Real.exp (-q i * y) := by
  intro j
  obtain ⟨C, hC, hb⟩ := hbound j
  refine ⟨C, hC, ?_⟩
  intro i y hy
  exact (hb i y hy).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hqp i)) (hY.trans hy))) hC.le)

/-- Sums preserve the common rate and positive per-order constants. -/
theorem exists_uniform_sum_bound {I : Type*}
    (f g : I → ℝ → ℝ) (p : I → ℝ) (Y : ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ C * Real.exp (-p i * y))
    (hgb : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (g i) y| ≤ C * Real.exp (-p i * y)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun t => f i t + g i t) y| ≤ C * Real.exp (-p i * y) := by
  intro j
  obtain ⟨A, hA, ha⟩ := hfb j
  obtain ⟨B, hB, hb⟩ := hgb j
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro i y hy
  rw [iteratedDeriv_fun_add ((contDiff_infty.mp (hf i) j).contDiffAt)
    ((contDiff_infty.mp (hg i) j).contDiffAt)]
  exact (abs_add_le _ _).trans ((add_le_add (ha i y hy) (hb i y hy)).trans_eq (add_mul _ _ _).symm)

/-- Uniformly bounded scalar multipliers preserve all decay exponents. -/
theorem exists_uniform_const_mul_bound {I : Type*}
    (f : I → ℝ → ℝ) (a p : I → ℝ) (Y M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M)
    (hbound : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (f i) y| ≤ C * Real.exp (-p i * y)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun t => a i * f i t) y| ≤ C * Real.exp (-p i * y) := by
  intro j
  obtain ⟨C, hC, hb⟩ := hbound j
  refine ⟨(M + 1) * C, mul_pos (by linarith only [hM]) hC, ?_⟩
  intro i y hy
  rw [iteratedDeriv_const_mul_field, abs_mul]
  calc
    _ ≤ M * (C * Real.exp (-p i * y)) :=
      mul_le_mul (ha i) (hb i y hy) (abs_nonneg _) hM
    _ ≤ (M + 1) * (C * Real.exp (-p i * y)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC.le (Real.exp_pos _).le)
    _ = ((M + 1) * C) * Real.exp (-p i * y) := by ring

end GiantVortex.RightTailJetBounds

end
