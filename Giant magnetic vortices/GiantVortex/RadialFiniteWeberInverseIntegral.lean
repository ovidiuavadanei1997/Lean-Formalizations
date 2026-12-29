module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite inverse-cube integral, with no asymptotic or tail convention. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

theorem integral_inverse_cube_le {L T : ℝ} (hL : 0 < L) (hLT : L ≤ T) :
    (∫ η in L..T, 1 / η ^ 3) ≤ 1 / (2 * L ^ 2) := by
  have hz : (0 : ℝ) ∉ Set.uIcc L T := by rw [Set.uIcc_of_le hLT]; exact fun h => (not_le_of_gt hL) h.1
  have he := integral_zpow (a := L) (b := T) (n := (-3 : ℤ)) (Or.inr ⟨by norm_num, hz⟩)
  norm_num only [Int.reduceAdd, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_ofNat, one_div] at he
  simp only [one_div]
  norm_num only [zpow_ofNat] at he
  rw [he]
  have ht : (0 : ℝ) ≤ (T ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg T)
  ring_nf at ht ⊢
  linarith only [ht]

theorem integral_le_inverse_cube {L T D : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hLT : L ≤ T) (hD : 0 ≤ D)
    (hf : ContinuousOn f (Icc L T)) (hbound : ∀ η ∈ Icc L T, f η ≤ D / η ^ 3) :
    (∫ η in L..T, f η) ≤ D / (2 * L ^ 2) := by
  have hg : ContinuousOn (fun η : ℝ => D / η ^ 3) (Icc L T) := continuousOn_const.div (continuousOn_id.pow 3) (fun η hη => (pow_pos (hL.trans_le hη.1) 3).ne')
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hLT (hf.intervalIntegrable_of_Icc hLT) (hg.intervalIntegrable_of_Icc hLT) hbound
  have he : (∫ η in L..T, D / η ^ 3) = D * (∫ η in L..T, 1 / η ^ 3) := by simp only [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul]
  have hscaled := mul_le_mul_of_nonneg_left (integral_inverse_cube_le hL hLT) hD
  rw [he] at hmono
  exact hmono.trans (by simpa only [← mul_div_assoc, mul_one] using hscaled)

end GiantVortex.RadialFiniteWeber
end
