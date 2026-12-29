module

public import GiantVortex.FiniteWeberVolterraBounds

/-! Integrability and mass control of the actual improper Volterra kernels.
Integrability is obtained from the weighted defect, before splitting tails. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

theorem integrableOn_kernel_product {S : Set ℝ} (hS : MeasurableSet S)
    {K p E f : ℝ → ℝ} {F : ℝ}
    (hi : IntegrableOn (fun s => |E s| / p s) S)
    (hm : AEStronglyMeasurable (fun s => K s * E s * f s) (volume.restrict S))
    (hp : ∀ s ∈ S, 0 < p s)
    (hK : ∀ s ∈ S, 0 ≤ K s ∧ K s ≤ 1 / (2 * p s))
    (hf : ∀ s ∈ S, |f s| ≤ F) :
    IntegrableOn (fun s => K s * E s * f s) S := by
  exact (hi.mul_const (F / 2)).mono' hm
    ((ae_restrict_mem hS).mono fun s hs => (Real.norm_eq_abs _).trans_le
      (abs_kernel_product_le (hp s hs) (hK s hs).1 (hK s hs).2 (hf s hs)))

theorem abs_setIntegral_kernel_product_le {S : Set ℝ} (hS : MeasurableSet S)
    {K p E f : ℝ → ℝ} {F : ℝ}
    (hi : IntegrableOn (fun s => |E s| / p s) S)
    (hp : ∀ s ∈ S, 0 < p s)
    (hK : ∀ s ∈ S, 0 ≤ K s ∧ K s ≤ 1 / (2 * p s))
    (hf : ∀ s ∈ S, |f s| ≤ F) :
    |∫ s in S, K s * E s * f s| ≤ (∫ s in S, |E s| / p s) * (F / 2) := by
  have hb := norm_integral_le_of_norm_le (hi.mul_const (F / 2))
    ((ae_restrict_mem hS).mono fun s hs => (Real.norm_eq_abs _).trans_le
      (abs_kernel_product_le (hp s hs) (hK s hs).1 (hK s hs).2 (hf s hs)))
  simpa only [Real.norm_eq_abs, integral_mul_const] using hb

end GiantVortex.TerminalWKB
end
