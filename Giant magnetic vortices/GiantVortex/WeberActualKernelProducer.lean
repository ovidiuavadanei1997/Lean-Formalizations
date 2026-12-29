module

public import GiantVortex.WeberActualKernelBounds

/-! Actual-model kernel producer. Every comparison premise of the generic
kernel transfer is discharged from the raw model ODE and normalization. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.WeberActualModelKernel

theorem kernel_eq_intervalIntegral {c : ℝ} (D : C(Iic c, ℝ)) {t x : ℝ}
    (htx : t ≤ x) :
    kernel D x t = clamp D t ^ 2 *
      ∫ s : ℝ in t..x, (clamp D s)⁻¹ ^ 2 := by
  rw [intervalIntegral.integral_of_le htx, ← integral_Icc_eq_integral_Ioc]
  simp only [kernel, inv_pow]

theorem normalized_scalar_kernel_bounds (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
    ∀ D E : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) (Iic (-κ)) (x : ℝ)) →
      Tendsto (fun x : Iic (-κ) => D x /
        (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) →
      (∀ y : Iic (-κ),
        (5 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν : ℝ) y ≤ D y ∧
        0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν : ℝ) y) ∧
      Continuous (fun p : ℝ × ℝ => kernel D p.1 p.2) ∧
      (∀ x t : ℝ, 0 ≤ kernel D x t) ∧
      (∀ x : ℝ, kernel D x x = 0) ∧
      (∀ x t : ℝ, x < t → kernel D x t = 0) ∧
      ∀ (X : ℝ), κ ≤ X → ∀ t x : ℝ, t ≤ -X → x ≤ -X →
        kernel D x t ≤ 16 / sqrt (1 + t ^ 2) := by
  dsimp only
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
  intro D E hDE hnorm
  have hc := scalar_model_comparison ν D E hDE hnorm
  have hn := PrivateWeberModelCutoff.model_cutoff_estimates ν
  refine ⟨hc, kernel_joint_continuous D (fun y => (hc y).2.1),
    kernel_nonneg D, kernel_diagonal D, ?_, ?_⟩
  · exact fun x t hxt => kernel_eq_zero_of_lt D hxt
  · intro X hX t x ht hx
    exact kernel_le_weight ν.property hn.1 hn.2.2.1 D hc
      (ht.trans (neg_le_neg hX)) (hx.trans (neg_le_neg hX))

/-- A locally chosen actual normalized scalar model supplies all kernel
properties. The witness comes from genuine model existence and no model
function is globally selected by a definition. The literal constant 16
precedes every later restriction and perturbation. -/
theorem exists_normalized_model_kernel (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
    ∃ D E : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) (Iic (-κ)) (x : ℝ)) ∧
      Tendsto (fun x : Iic (-κ) => D x /
        (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
      (∀ y : Iic (-κ),
        (5 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν : ℝ) y ≤ D y ∧
        0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν : ℝ) y) ∧
      Continuous (fun p : ℝ × ℝ => kernel D p.1 p.2) ∧
      (∀ x t : ℝ, 0 ≤ kernel D x t) ∧
      (∀ x : ℝ, kernel D x x = 0) ∧
      (∀ x t : ℝ, x < t → kernel D x t = 0) ∧
      ∀ (X : ℝ), κ ≤ X → ∀ t x : ℝ, t ≤ -X → x ≤ -X →
        kernel D x t ≤ 16 / sqrt (1 + t ^ 2) := by
  dsimp only
  obtain ⟨D, hD, _hunique⟩ := (weber_model_scalar_well_defined ν).2.1
  obtain ⟨E, hDE⟩ := hD.1
  exact ⟨D, E, hDE, hD.2, normalized_scalar_kernel_bounds ν D E hDE hD.2⟩

end GiantVortex.WeberActualModelKernel

end
