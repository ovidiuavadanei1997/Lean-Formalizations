module

public import GiantVortex.WeberActualModelKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Transfer of the explicit weight kernel bound to the actual normalized model. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.WeberActualModelKernel

private theorem inverse_square_comparison {d m : ℝ} (hm : 0 < m)
    (hd : (5 / 7 : ℝ) * m ≤ d) :
    (d ^ 2)⁻¹ ≤ (49 / 25 : ℝ) * (m ^ 2)⁻¹ := by
  have hl : 0 < (5 / 7 : ℝ) * m := mul_pos (by norm_num) hm
  have hdpos : 0 < d := hl.trans_le hd
  calc
    (d ^ 2)⁻¹ ≤ (((5 / 7 : ℝ) * m) ^ 2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos hdpos) (sq_pos_of_pos hl)).2
        ((sq_le_sq₀ hl.le hdpos.le).2 hd)
    _ = (49 / 25 : ℝ) * (m ^ 2)⁻¹ := by
      norm_num only [mul_pow, mul_inv_rev, inv_pow, inv_div, one_div, inv_inv]
      ring

theorem kernel_le_model_kernel {ν κ : ℝ} (hκ : 0 < κ)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    {t x : ℝ} (htx : t ≤ x) (hx : x ≤ -κ) :
    kernel D x t ≤ (81 / 25 : ℝ) * PrivateWeberModelKernel.kernel ν x t := by
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos hκ)
  have ht : t ≤ -κ := htx.trans hx
  have htneg : t < 0 := htx.trans_lt hxneg
  have hDpos : ∀ y, 0 < D y := fun y => (hD y).2.1
  have hactual := (inverseSquare_continuous D hDpos).integrableOn_Icc (μ := volume) (a := t) (b := x)
  have hmodel := PrivateWeberModelKernel.inverseSquare_integrableOn ν (t := t) hxneg
  have hint : (∫ s : ℝ in Icc t x, (clamp D s ^ 2)⁻¹) ≤
      (49 / 25 : ℝ) * ∫ s : ℝ in Icc t x, PrivateWeberModelKernel.inverseSquare ν s := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hactual (hmodel.const_mul _) measurableSet_Icc
    intro s hs
    have hsκ : s ≤ -κ := hs.2.trans hx
    rw [clamp_apply D hsκ]
    exact inverse_square_comparison
      (PrivateWeberModelKernel.weight_pos ν (hs.2.trans_lt hxneg)) (hD ⟨s, hsκ⟩).1
  have hupper : clamp D t ^ 2 ≤
      (81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2 := by
    rw [clamp_apply D ht]
    have hw : 0 ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν t :=
      mul_nonneg (by norm_num) (PrivateWeberModelKernel.weight_pos ν htneg).le
    have hsq := (sq_le_sq₀ (hD ⟨t, ht⟩).2.1.le hw).2 (hD ⟨t, ht⟩).2.2
    calc
      D ⟨t, ht⟩ ^ 2 ≤ ((9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν t) ^ 2 := hsq
      _ = (81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2 := by ring
  have hIm : 0 ≤ ∫ s : ℝ in Icc t x, PrivateWeberModelKernel.inverseSquare ν s :=
    setIntegral_nonneg measurableSet_Icc
      (fun s hs => (PrivateWeberModelKernel.inverseSquare_pos ν (hs.2.trans_lt hxneg)).le)
  calc
    kernel D x t ≤ clamp D t ^ 2 *
        ((49 / 25 : ℝ) * ∫ s : ℝ in Icc t x, PrivateWeberModelKernel.inverseSquare ν s) :=
      mul_le_mul_of_nonneg_left hint (sq_nonneg _)
    _ ≤ ((81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2) *
        ((49 / 25 : ℝ) * ∫ s : ℝ in Icc t x, PrivateWeberModelKernel.inverseSquare ν s) :=
      mul_le_mul_of_nonneg_right hupper (mul_nonneg (by norm_num) hIm)
    _ = (81 / 25 : ℝ) * PrivateWeberModelKernel.kernel ν x t := by
      dsimp only [PrivateWeberModelKernel.kernel]
      ring

theorem sqrt_one_add_square_le_two_abs {t : ℝ} (ht : 1 ≤ |t|) :
    sqrt (1 + t ^ 2) ≤ 2 * |t| := by
  apply (sqrt_le_iff).2
  refine ⟨mul_nonneg (by norm_num) (abs_nonneg _), ?_⟩
  have ht2 : 1 ≤ t ^ 2 := by
    calc
      1 = (1 : ℝ) ^ 2 := by norm_num
      _ ≤ |t| ^ 2 := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).2 ht
      _ = t ^ 2 := sq_abs t
  rw [mul_pow, sq_abs]
  nlinarith only [ht2]

theorem kernel_le_weight {ν κ : ℝ} (hν : 0 < ν) (hκone : 1 ≤ κ)
    (hcut : 2 * ν ≤ κ ^ 2) (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    {t x : ℝ} (ht : t ≤ -κ) (hx : x ≤ -κ) :
    kernel D x t ≤ 16 / sqrt (1 + t ^ 2) := by
  have hκpos : 0 < κ := zero_lt_one.trans_le hκone
  have htneg : t < 0 := ht.trans_lt (neg_neg_of_pos hκpos)
  have habspos : 0 < |t| := abs_pos.mpr htneg.ne
  have hsqrtpos : 0 < sqrt (1 + t ^ 2) := sqrt_pos.2 (by positivity)
  have habsone : 1 ≤ |t| := by
    rw [abs_of_neg htneg]
    linarith only [ht, hκone]
  by_cases htx : t ≤ x
  · have hmodel := (PrivateWeberModelKernel.kernel_bounds hν hκone hcut htx hx).2
    calc
      kernel D x t ≤ (81 / 25 : ℝ) * PrivateWeberModelKernel.kernel ν x t :=
        kernel_le_model_kernel hκpos D hD htx hx
      _ ≤ (81 / 25 : ℝ) * (2 / |t|) :=
        mul_le_mul_of_nonneg_left hmodel (by norm_num)
      _ ≤ 16 / sqrt (1 + t ^ 2) := by
        apply (le_div_iff₀ hsqrtpos).2
        have hratio : (81 / 25 : ℝ) * (2 / |t|) ≤ 8 / |t| := by
          rw [← mul_div_assoc]
          apply (div_le_div_iff_of_pos_right habspos).2
          norm_num
        have hsqrt := sqrt_one_add_square_le_two_abs habsone
        calc
          (81 / 25 : ℝ) * (2 / |t|) * sqrt (1 + t ^ 2) ≤
              (8 / |t|) * sqrt (1 + t ^ 2) := mul_le_mul_of_nonneg_right hratio hsqrtpos.le
          _ ≤ (8 / |t|) * (2 * |t|) :=
            mul_le_mul_of_nonneg_left hsqrt (div_nonneg (by norm_num) habspos.le)
          _ = 16 := by field_simp; ring
  · rw [kernel_eq_zero_of_lt D (lt_of_not_ge htx)]
    exact div_nonneg (by norm_num) hsqrtpos.le

end GiantVortex.WeberActualModelKernel

end
