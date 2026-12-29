module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the inhomogeneous equations before estimating the second
derivative. All derivatives at the cutoff are taken within the ray. -/

public section
open Set
namespace GiantVortex.ForwardTailGreen

theorem response_difference_second {K R q y : ℝ} (ν : Fin 2) {F : ℝ}
    {w v w1 v1 : ℝ → ℝ} (hy : y ∈ Ici K)
    (hw : ∀ t ∈ Ici K, HasDerivWithinAt w (w1 t) (Ici K) t)
    (hv : ∀ t ∈ Ici K, HasDerivWithinAt v (v1 t) (Ici K) t)
    (hw1 : HasDerivWithinAt w1
      (-1 / (R + y) * w1 y + (q ^ 2 + (ν.val : ℝ) ^ 2 / (R + y) ^ 2) * w y + F) (Ici K) y)
    (hv1 : HasDerivWithinAt v1 (q ^ 2 * v y + F) (Ici K) y) :
    iteratedDerivWithin 2 (fun t => w t - v t) (Ici K) y =
      q ^ 2 * (w y - v y) + (-1 / (R + y)) * w1 y +
        ((ν.val : ℝ) ^ 2 / (R + y) ^ 2) * w y := by
  change iteratedDerivWithin (1 + 1) _ _ _ = _
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  refine (((hw1.sub hv1).congr_of_mem (fun t ht =>
    ((hw t ht).sub (hv t ht)).derivWithin (uniqueDiffOn_Ici K t ht)) hy).derivWithin
    (uniqueDiffOn_Ici K y hy)).trans ?_
  ring

theorem response_difference_second_bound {u q w w1 d B E W : ℝ}
    (ν : Fin 2) (hu : 1 ≤ u) (hq : 0 < q) (hq4 : q ≤ 4) (hW : 1 / u ≤ W)
    (hw : |w| ≤ B) (hw1 : |w1| ≤ B) (hd : |d| ≤ E) :
    |q ^ 2 * d + (-1 / u) * w1 + ((ν.val : ℝ) ^ 2 / u ^ 2) * w| ≤
      16 * E + 2 * W * B := by
  have hu₀ := zero_lt_one.trans_le hu
  have hW₀ := (div_nonneg zero_le_one hu₀.le).trans hW
  have hq₂ : |q ^ 2| ≤ 16 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ hq.le hq4 2).trans (by norm_num)
  have hc : |-1 / u| ≤ W := by rw [abs_div, abs_neg, abs_one, abs_of_pos hu₀]; exact hW
  have ha : |(ν.val : ℝ) ^ 2 / u ^ 2| ≤ W := by
    have hn : (ν.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ν.isLt
    have hn₂ : (ν.val : ℝ) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (Nat.cast_nonneg ν.val) hn 2
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div₀ zero_le_one hn₂ hu₀ (le_self_pow₀ hu (by decide : (2 : ℕ) ≠ 0))).trans hW
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have hb := mul_le_mul hq₂ hd (abs_nonneg _) (by norm_num)
  have hb₁ := mul_le_mul hc hw1 (abs_nonneg _) hW₀
  have hb₂ := mul_le_mul ha hw (abs_nonneg _) hW₀
  linarith only [hb, hb₁, hb₂]

end GiantVortex.ForwardTailGreen
end
