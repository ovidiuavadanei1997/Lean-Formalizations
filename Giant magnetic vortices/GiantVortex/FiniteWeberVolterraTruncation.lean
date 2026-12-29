module

public import GiantVortex.FiniteWeberVolterraSlopeBounds
import Mathlib.Tactic.Ring

/-! Literal truncation of the terminal Volterra integral. The action remains
based at the same left endpoint when the terminal endpoint is shortened. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeber
namespace GiantVortex.FiniteWeberVolterra

theorem terminalValue_sub_truncation {a b M x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a M) (hMb : M ≤ b) :
    terminalValue p E f a b x - terminalValue p E f a M x =
      ∫ s in M..b, terminalKernel p a x s * E s * f s := by
  have hsub : Icc a M ⊆ Icc a b := Icc_subset_Icc le_rfl hMb
  rw [terminalValue_eq_integral hp hE hf hp0 (hsub hx),
    terminalValue_eq_integral (hp.mono hsub) (hE.mono hsub) (hf.mono hsub)
      (fun s hs => hp0 s (hsub hs)) hx]
  exact intervalIntegral.integral_interval_sub_left
    (((((continuousOn_terminalKernel hp hp0 x).mul hE).mul hf).mono
      (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc (hx.2.trans hMb))
    (((((continuousOn_terminalKernel hp hp0 x).mul hE).mul hf).mono
      (Icc_subset_Icc hx.1 hMb)).intervalIntegrable_of_Icc hx.2)

theorem abs_terminalValue_sub_truncation_le {a b M x F : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a M) (hMb : M ≤ b)
    (hbound : ∀ s ∈ Icc M b, |f s| ≤ F) :
    |terminalValue p E f a b x - terminalValue p E f a M x| ≤
      (∫ s in M..b, |E s| / p s) * (F / 2) := by
  rw [terminalValue_sub_truncation hp hE hf hp0 hx hMb]
  exact abs_integral_kernel_le hMb
    (hp.mono (Icc_subset_Icc (hx.1.trans hx.2) le_rfl))
    (hE.mono (Icc_subset_Icc (hx.1.trans hx.2) le_rfl))
    (fun s hs => hp0 s ⟨hx.1.trans (hx.2.trans hs.1), hs.2⟩)
    (fun s hs => terminalKernel_bounds
      (monotoneOn_action p hp (fun t ht => (hp0 t ht).le)
        ⟨hx.1, hx.2.trans hMb⟩ ⟨hx.1.trans (hx.2.trans hs.1), hs.2⟩
        (hx.2.trans hs.1))
      (hp0 s ⟨hx.1.trans (hx.2.trans hs.1), hs.2⟩)) hbound

theorem terminalSlope_sub_truncation {a b M x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a M) (hMb : M ≤ b) :
    terminalSlope p E f a b x - terminalSlope p E f a M x =
      -(2 * p x) * ∫ s in M..b, terminalSlopeKernel p a x s * E s * f s := by
  have hk : ContinuousOn (fun s => terminalSlopeKernel p a x s * E s * f s)
      (Icc a b) :=
    (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((HasDerivWithinAt.continuousOn (fun s hs => hasDerivWithinAt_action p hp hs)).sub
        continuousOn_const))).div (continuousOn_const.mul hp)
      (fun s hs => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 s hs).ne')).mul hE).mul hf
  rw [terminalSlope_eq_integral, terminalSlope_eq_integral, ← mul_sub,
    intervalIntegral.integral_interval_sub_left
      ((hk.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc (hx.2.trans hMb))
      ((hk.mono (Icc_subset_Icc hx.1 hMb)).intervalIntegrable_of_Icc hx.2)]

theorem abs_terminalSlope_sub_truncation_div_le {a b M x F : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a M) (hMb : M ≤ b)
    (hbound : ∀ s ∈ Icc M b, |f s| ≤ F) :
    |terminalSlope p E f a b x - terminalSlope p E f a M x| / p x ≤
      (∫ s in M..b, |E s| / p s) * F := by
  rw [terminalSlope_sub_truncation hp hE hf hp0 hx hMb,
    neg_mul, abs_neg, abs_two_mul_div (hp0 x ⟨hx.1, hx.2.trans hMb⟩)]
  have hb := abs_integral_kernel_le hMb
    (hp.mono (Icc_subset_Icc (hx.1.trans hx.2) le_rfl))
    (hE.mono (Icc_subset_Icc (hx.1.trans hx.2) le_rfl))
    (fun s hs => hp0 s ⟨hx.1.trans (hx.2.trans hs.1), hs.2⟩)
    (fun s hs => terminalSlopeKernel_bounds
      (monotoneOn_action p hp (fun t ht => (hp0 t ht).le)
        ⟨hx.1, hx.2.trans hMb⟩ ⟨hx.1.trans (hx.2.trans hs.1), hs.2⟩
        (hx.2.trans hs.1))
      (hp0 s ⟨hx.1.trans (hx.2.trans hs.1), hs.2⟩)) hbound
  exact (mul_le_mul_of_nonneg_left hb zero_le_two).trans_eq (by ring)

end GiantVortex.FiniteWeberVolterra
end
