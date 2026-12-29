module

public import GiantVortex.WeberActualKernelProducer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine positive-reference comparison of the canonical literal kernels.
Positivity and actual finite inverse-square integrability are produced before
the integral comparison. The carrier is the whole common closed ray; clamps
extend its comparisons to every real argument, including empty Icc inputs.
No ODE, model normalization or kernel bound is assumed. -/

public section

open Real Set MeasureTheory

namespace GiantVortex.LeftlineKernelComparisonV1

open WeberActualModelKernel

/-- A true positive lower comparison supplies D positivity, global clamped
inverse-square comparison and actual finite Icc integrability for BOTH inputs. -/
theorem positive_lower_comparison_preparation {c L : ℝ} (hL : 0 < L)
    (D E : C(Iic c, ℝ)) (hE : ∀ z : Iic c, 0 < E z)
    (hLower : ∀ z : Iic c, L * E z ≤ D z) :
    (∀ z : Iic c, 0 < D z) ∧
      (∀ s : ℝ, (clamp D s ^ 2)⁻¹ ≤ (L ^ 2)⁻¹ * (clamp E s ^ 2)⁻¹) ∧
      (∀ t x : ℝ,
        IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹) (Icc t x) ∧
        IntegrableOn (fun s : ℝ => (clamp E s ^ 2)⁻¹) (Icc t x)) := by
  have hD : ∀ z : Iic c, 0 < D z := fun z => (mul_pos hL (hE z)).trans_le (hLower z)
  refine ⟨hD, ?_, ?_⟩
  · intro s
    have hl : L * clamp E s ≤ clamp D s := by
      simpa only [clamp] using hLower ⟨min s c, mem_Iic.mpr (min_le_right s c)⟩
    have hlpos : 0 < L * clamp E s := mul_pos hL (clamp_pos E hE s)
    calc
      (clamp D s ^ 2)⁻¹ ≤ ((L * clamp E s) ^ 2)⁻¹ :=
        (inv_le_inv₀ (sq_pos_of_pos (clamp_pos D hD s)) (sq_pos_of_pos hlpos)).2
          ((sq_le_sq₀ hlpos.le (clamp_pos D hD s).le).2 hl)
      _ = _ := by rw [mul_pow, mul_inv_rev]; ring
  · intro t x
    exact ⟨(inverseSquare_continuous D hD).integrableOn_Icc (μ := volume),
      (inverseSquare_continuous E hE).integrableOn_Icc (μ := volume)⟩

/-- The literal Volterra kernel comparison is valid for ALL real x,t on
the common clamped carrier, including the diagonal and the empty-Icc region. -/
theorem kernel_le_of_two_sided_comparison {c L U : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (D E : C(Iic c, ℝ)) (hE : ∀ z : Iic c, 0 < E z)
    (hComp : ∀ z : Iic c, L * E z ≤ D z ∧ D z ≤ U * E z) (x t : ℝ) :
    kernel D x t ≤ (U / L) ^ 2 * kernel E x t := by
  have hp := positive_lower_comparison_preparation hL D E hE (fun z => (hComp z).1)
  have hD := hp.1
  have hiD := (hp.2.2 t x).1
  have hiE := (hp.2.2 t x).2
  have hint : (∫ s : ℝ in Icc t x, (clamp D s ^ 2)⁻¹) ≤
      (L ^ 2)⁻¹ * ∫ s : ℝ in Icc t x, (clamp E s ^ 2)⁻¹ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hiD (hiE.const_mul _) measurableSet_Icc
    intro s hs
    exact hp.2.1 s
  have hUpper : clamp D t ≤ U * clamp E t := by
    simpa only [clamp] using (hComp ⟨min t c, mem_Iic.mpr (min_le_right t c)⟩).2
  have hUpperSq : clamp D t ^ 2 ≤ U ^ 2 * clamp E t ^ 2 := by
    have hh := (sq_le_sq₀ (clamp_pos D hD t).le
      (mul_nonneg hU (clamp_pos E hE t).le)).2 hUpper
    simpa only [mul_pow] using hh
  have hIE : 0 ≤ ∫ s : ℝ in Icc t x, (clamp E s ^ 2)⁻¹ :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
  calc
    kernel D x t ≤ clamp D t ^ 2 *
        ((L ^ 2)⁻¹ * ∫ s : ℝ in Icc t x, (clamp E s ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hint (sq_nonneg _)
    _ ≤ (U ^ 2 * clamp E t ^ 2) *
        ((L ^ 2)⁻¹ * ∫ s : ℝ in Icc t x, (clamp E s ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right hUpperSq (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hIE)
    _ = (U / L) ^ 2 * kernel E x t := by
      simp only [kernel, div_eq_mul_inv]
      ring

/-- The actual two-thirds/four-thirds ratio comparison gives the source's
simple factor4, without any source-model or kernel-bound premise. -/
theorem kernel_le_four_of_two_thirds_comparison {c : ℝ}
    (D E : C(Iic c, ℝ)) (hE : ∀ z : Iic c, 0 < E z)
    (hComp : ∀ z : Iic c, (2 / 3 : ℝ) * E z ≤ D z ∧ D z ≤ (4 / 3 : ℝ) * E z)
    (x t : ℝ) : kernel D x t ≤ 4 * kernel E x t := by
  simpa only [show ((4 / 3 : ℝ) / (2 / 3)) ^ 2 = (4 : ℝ) by norm_num] using
    kernel_le_of_two_sided_comparison (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num : (0 : ℝ) ≤ 4 / 3) D E hE hComp x t

end GiantVortex.LeftlineKernelComparisonV1

end
