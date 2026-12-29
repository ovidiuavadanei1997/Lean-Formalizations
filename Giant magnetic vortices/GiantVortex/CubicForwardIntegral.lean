module

public import GiantVortex.WeightedKernelTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The cubic moment produced by transporting the saturating weight in a
quadratic kernel bound. Keep the full decay rate at the base point. -/

public section
open Set MeasureTheory
namespace GiantVortex.ForwardTailGreen

private theorem cubic_exponential_majorant {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    (1 + t) ^ 3 * Real.exp (-(4 * δ) * t) ≤
      (1 + 1 / δ) ^ 3 * Real.exp (-δ * t) := by
  have he := Real.add_one_le_exp (δ * t)
  have he₁ : 1 ≤ Real.exp (δ * t) := Real.one_le_exp_iff.mpr (mul_nonneg hδ.le ht)
  have he₂ : t ≤ 1 / δ * Real.exp (δ * t) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith
  have hl : 1 + t ≤ (1 + 1 / δ) * Real.exp (δ * t) := by
    rw [add_mul, one_mul]
    exact add_le_add he₁ he₂
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 3)
    (Real.exp_pos (-(4 * δ) * t)).le).trans_eq ?_
  rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- After cancellation of the growing exponential, the remaining cubic
moment is bounded by an explicit multiple of the mass of exp(-δt). -/
theorem cubic_forward_integral {δ q y A M : ℝ} {D F : ℝ → ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hi : IntegrableOn (fun s => D s * F s) (Ici y))
    (hD : ∀ s ∈ Ici y, |D s| ≤ A * (1 + s - y) ^ 3 * Real.exp (q * (s - y)))
    (hF : ∀ s ∈ Ici y, |F s| ≤ M * Real.exp (-(q + 4 * δ) * s)) :
    |∫ s in Ici y, D s * F s| ≤
      A * ((1 + 1 / δ) ^ 3 / δ) * M * Real.exp (-(q + 4 * δ) * y) := by
  let B := A * M * Real.exp (-(q + 4 * δ) * y)
  have hB : 0 ≤ B := by unfold B; positivity
  have hdom : IntegrableOn (fun s => B * (1 + 1 / δ) ^ 3 * Real.exp (-δ * (s - y))) (Ici y) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := fun s =>
      B * (1 + 1 / δ) ^ 3 * Real.exp (-δ * (s - y)))).mpr
      ((shifted_exponential_tail_integrable hδ).const_mul _)
  have hr : ∀ᵐ s ∂volume.restrict (Ici y), ‖D s * F s‖ ≤
      B * (1 + 1 / δ) ^ 3 * Real.exp (-δ * (s - y)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
    have ht : 0 ≤ s - y := sub_nonneg.mpr hs
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ A * (1 + s - y) ^ 3 * Real.exp (q * (s - y)) *
          (M * Real.exp (-(q + 4 * δ) * s)) :=
        mul_le_mul (hD s hs) (hF s hs) (abs_nonneg _) ((abs_nonneg _).trans (hD s hs))
      _ = A * M * (1 + (s - y)) ^ 3 *
          (Real.exp (q * (s - y)) * Real.exp (-(q + 4 * δ) * s)) := by ring
      _ = B * ((1 + (s - y)) ^ 3 * Real.exp (-(4 * δ) * (s - y))) := by
        rw [forward_exponential_product]
        unfold B
        ring
      _ ≤ _ := by
        rw [mul_assoc B]
        exact mul_le_mul_of_nonneg_left (cubic_exponential_majorant hδ ht) hB
  have hv := (norm_integral_le_integral_norm (fun s => D s * F s)
    (μ := volume.restrict (Ici y))).trans (integral_mono_ae hi.norm hdom hr)
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ici_eq_integral_Ioi (x := y)
    (f := fun s => Real.exp (-δ * (s - y))), shifted_exponential_tail_integral hδ] at hv
  refine hv.trans_eq ?_
  unfold B
  ring

end GiantVortex.ForwardTailGreen
end
