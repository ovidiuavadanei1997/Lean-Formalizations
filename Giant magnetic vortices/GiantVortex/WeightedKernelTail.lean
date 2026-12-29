module

public import GiantVortex.AffineExponentialTail
import Mathlib.Tactic.Ring

/-! Generic weighted estimates for a forward integral with exponential growth. -/

public section
open Set MeasureTheory
namespace GiantVortex

/-- Exponential growth in the forward displacement cancels the leading source rate. -/
theorem forward_exponential_product {q c y s : ℝ} :
    Real.exp (q * (s - y)) * Real.exp (-(q + c) * s) =
      Real.exp (-(q + c) * y) * Real.exp (-c * (s - y)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- A forward kernel with an affine exponential envelope maps a faster decaying
continuous source to an integrable row with an explicit weighted bound. -/
theorem weighted_forward_kernel_tail {q c y C D : ℝ} {K F : ℝ → ℝ}
    (hc : 0 < c) (hy : 0 ≤ y) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : ContinuousOn K (Ici y)) (hF : ContinuousOn F (Ici y))
    (hKb : ∀ s ∈ Ici y, |K s| ≤ C * (1 + s - y) * Real.exp (q * (s - y)))
    (hFb : ∀ s ∈ Ici y, |F s| ≤ D * Real.exp (-(q + c) * s)) :
    IntegrableOn (fun s => K s * F s) (Ici y) ∧
      Real.exp (q * y) * |∫ s : ℝ in Ici y, K s * F s| ≤
        C * D * (1 / c + 1 / c ^ 2) * Real.exp (-c * y) := by
  have hrow : ∀ s ∈ Ici y, |K s * F s| ≤
      (C * D * Real.exp (-(q + c) * y)) * (1 + s - y) *
        Real.exp (-c * (s - y)) := by
    intro s hs
    rw [abs_mul]
    have hlin : 0 ≤ 1 + s - y := by
      simpa only [add_sub_assoc] using add_nonneg zero_le_one (sub_nonneg.mpr hs)
    calc
      |K s| * |F s| ≤ (C * (1 + s - y) * Real.exp (q * (s - y))) *
          (D * Real.exp (-(q + c) * s)) :=
        mul_le_mul (hKb s hs) (hFb s hs) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hC hlin) (Real.exp_pos _).le)
      _ = C * D * (1 + s - y) *
          (Real.exp (q * (s - y)) * Real.exp (-(q + c) * s)) := by ring
      _ = _ := by
        rw [forward_exponential_product]
        ring
  obtain ⟨hi, hb⟩ := affine_exponential_dominated_tail hc hy
    (mul_nonneg (mul_nonneg hC hD) (Real.exp_pos _).le) (hK.mul hF) hrow
  refine ⟨hi, ?_⟩
  calc
    Real.exp (q * y) * |∫ s : ℝ in Ici y, K s * F s| ≤
        Real.exp (q * y) * (C * D * Real.exp (-(q + c) * y) *
          (1 / c + 1 / c ^ 2)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = (C * D * (1 / c + 1 / c ^ 2)) *
        (Real.exp (q * y) * Real.exp (-(q + c) * y)) := by ring
    _ = _ := by
      rw [← Real.exp_add, show q * y + -(q + c) * y = -c * y by ring]

/-- Omitting the finite endpoint preserves the forward integral estimate. -/
theorem weighted_forward_kernel_tail_Ioi {q c y C D : ℝ} {K F : ℝ → ℝ}
    (hc : 0 < c) (hy : 0 ≤ y) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : ContinuousOn K (Ici y)) (hF : ContinuousOn F (Ici y))
    (hKb : ∀ s ∈ Ici y, |K s| ≤ C * (1 + s - y) * Real.exp (q * (s - y)))
    (hFb : ∀ s ∈ Ici y, |F s| ≤ D * Real.exp (-(q + c) * s)) :
    IntegrableOn (fun s => K s * F s) (Ioi y) ∧
      Real.exp (q * y) * |∫ s : ℝ in Ioi y, K s * F s| ≤
        C * D * (1 / c + 1 / c ^ 2) * Real.exp (-c * y) := by
  obtain ⟨hi, hb⟩ := weighted_forward_kernel_tail hc hy hC hD hK hF hKb hFb
  exact ⟨(integrableOn_Ici_iff_integrableOn_Ioi (f := fun s => K s * F s)).mp hi,
    by simpa only [integral_Ici_eq_integral_Ioi] using hb⟩

end GiantVortex
end
