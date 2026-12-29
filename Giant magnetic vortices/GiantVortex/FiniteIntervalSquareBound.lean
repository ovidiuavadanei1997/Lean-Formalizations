module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.NormNum

/-! Elementary square-integral estimates on finite real intervals. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalCalculus

theorem integral_sq_Ioc_le_of_bound {f : ℝ → ℝ} {a b A : ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A)
    (hbound : ∀ r ∈ Ioc a b, |f r| ≤ A) :
    (∫ r in Ioc a b, f r ^ 2) ≤ (b - a) * A ^ 2 := by
  have hs : ∀ r ∈ Ioc a b, ‖f r ^ 2‖ ≤ A ^ 2 := fun r hr => by
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
      (sq_le_sq₀ (abs_nonneg (f r)) hA).mpr (hbound r hr)
  exact (le_abs_self _).trans (by
    simpa [Real.volume_Ioc, max_eq_left (sub_nonneg.mpr hab), mul_comm] using
      norm_setIntegral_le_of_norm_le_const
        (by simp : volume (Ioc a b) < ⊤) hs)

theorem integral_sq_Ioc_le_of_split_bound {f : ℝ → ℝ} {T R A B : ℝ}
    (hT : 1 ≤ T) (hTR : T ≤ R) (hA : 0 ≤ A)
    (hi : IntegrableOn (fun r => f r ^ 2) (Ioc 0 T))
    (hsmall : (∫ r in Ioc (0 : ℝ) 1, f r ^ 2) ≤ B)
    (hbound : ∀ r ∈ Ioc 1 T, |f r| ≤ A) :
    (∫ r in Ioc (0 : ℝ) T, f r ^ 2) ≤ B + R * A ^ 2 := by
  have hleft : IntegrableOn (fun r => f r ^ 2) (Ioc 0 1) :=
    hi.mono_set (Ioc_subset_Ioc le_rfl hT)
  have hright : IntegrableOn (fun r => f r ^ 2) (Ioc 1 T) :=
    hi.mono_set (Ioc_subset_Ioc zero_le_one le_rfl)
  have hsplit : (∫ r in Ioc (0 : ℝ) T, f r ^ 2) =
      (∫ r in Ioc (0 : ℝ) 1, f r ^ 2) + ∫ r in Ioc (1 : ℝ) T, f r ^ 2 := by
    simpa only [Ioc_union_Ioc_eq_Ioc zero_le_one hT] using
      (setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl (1 : ℝ)))
        measurableSet_Ioc hleft hright)
  exact hsplit.trans_le (add_le_add hsmall
    ((integral_sq_Ioc_le_of_bound hT hA hbound).trans
      (mul_le_mul_of_nonneg_right ((sub_le_self T zero_le_one).trans hTR) (sq_nonneg A))))

end GiantVortex.IntervalCalculus
end
