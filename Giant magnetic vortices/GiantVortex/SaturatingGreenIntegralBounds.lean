module

public import GiantVortex.CubicForwardIntegral
public import GiantVortex.SaturatingBesselWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two Green rows use the same moment. In the comparison estimate,
weight transport costs one power of the forward displacement. -/

public section
open Set MeasureTheory
namespace GiantVortex.ForwardTailGreen

theorem affine_row_integral_bound {δ q y C M : ℝ} {D F : ℝ → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : IntegrableOn (fun s => D s * F s) (Ici y))
    (hD : ∀ s ∈ Ici y, |D s| ≤ C * (1 + s - y) * Real.exp (q * (s - y)))
    (hF : ∀ s ∈ Ici y, |F s| ≤ M * Real.exp (-(q + 4 * δ) * s)) :
    |∫ s in Ici y, D s * F s| ≤
      C * ((1 + 1 / δ) ^ 3 / δ) * M * Real.exp (-(q + 4 * δ) * y) := by
  refine cubic_forward_integral hδ hC hM hi ?_ hF
  intro s hs
  have ht : 1 ≤ 1 + s - y := by linarith only [show y ≤ s from hs]
  exact (hD s hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide : (3 : ℕ) ≠ 0)) hC) (Real.exp_pos _).le)

/-- Bound the difference of the two literal, absolutely convergent integrals. -/
theorem saturating_row_integral_bound {K R δ q y C M : ℝ} {D P F : ℝ → ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hy : K ≤ y) (hδ : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : IntegrableOn (fun s => D s * F s) (Ici y))
    (hi' : IntegrableOn (fun s => P s * F s) (Ici y))
    (hD : ∀ s ∈ Ici y, |D s - P s| ≤ C * (1 + s - y) ^ 2 * Real.exp (q * (s - y)) *
      min ((1 + s - K) / (R + K)) 1)
    (hF : ∀ s ∈ Ici y, |F s| ≤ M * Real.exp (-(q + 4 * δ) * s)) :
    |(∫ s in Ici y, D s * F s) - ∫ s in Ici y, P s * F s| ≤
      C * ((1 + 1 / δ) ^ 3 / δ) * M * min ((1 + y - K) / (R + K)) 1 *
        Real.exp (-(q + 4 * δ) * y) := by
  let w := min ((1 + y - K) / (R + K)) 1
  have hw : 0 ≤ w := (div_nonneg zero_le_one (by linarith only [hR, hK, hy] : 0 ≤ R + y)).trans
    (saturating_weight_reciprocal K R y hK hR hy)
  have he (s : ℝ) : D s * F s - P s * F s = (D s - P s) * F s := by ring
  have hd : IntegrableOn (fun s => (D s - P s) * F s) (Ici y) :=
    (hi.sub hi').congr_fun (fun s _ => he s) measurableSet_Ici
  rw [← integral_sub hi hi']
  simp_rw [he]
  refine (cubic_forward_integral hδ (mul_nonneg hC hw) hM hd ?_ hF).trans_eq ?_
  · intro s hs
    refine (hD s hs).trans ?_
    have ht := saturating_weight_transport K R y s hK hR hy hs
    refine (mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ C * (1 + s - y) ^ 2 * Real.exp (q * (s - y)))).trans_eq ?_
    unfold w
    ring
  · unfold w
    ring

end GiantVortex.ForwardTailGreen
end
