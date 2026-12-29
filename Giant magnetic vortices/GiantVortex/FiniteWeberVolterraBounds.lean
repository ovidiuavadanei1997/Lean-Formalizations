module

public import GiantVortex.FiniteWeberVolterraValues
import Mathlib.Tactic.Ring

/-! Weighted mass estimates for the literal finite Volterra operators. -/

public section

open Set Real MeasureTheory
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

theorem abs_kernel_product_le {k P e f M : ℝ}
    (hP : 0 < P) (hk0 : 0 ≤ k) (hk : k ≤ 1 / (2 * P)) (hf : |f| ≤ M) :
    |k * e * f| ≤ (|e| / P) * (M / 2) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hk0]
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_right hk (abs_nonneg e)) hf (abs_nonneg f)
    (mul_nonneg (one_div_nonneg.mpr (mul_pos zero_lt_two hP).le) (abs_nonneg e))
  convert h using 1
  ring

theorem abs_integral_kernel_le {a b M : ℝ} {K p E f : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b))
    (hE : ContinuousOn E (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hK : ∀ s ∈ Icc a b, 0 ≤ K s ∧ K s ≤ 1 / (2 * p s))
    (hf : ∀ s ∈ Icc a b, |f s| ≤ M) :
    |∫ s in a..b, K s * E s * f s| ≤
      (∫ s in a..b, |E s| / p s) * (M / 2) := by
  have hm : IntervalIntegrable (fun s => |E s| / p s) volume a b :=
    (hE.abs.div hp (fun s hs => (hp0 s hs).ne')).intervalIntegrable_of_Icc hab
  have hpoint : ∀ s ∈ Icc a b, ‖K s * E s * f s‖ ≤ (|E s| / p s) * (M / 2) :=
    fun s hs => (Real.norm_eq_abs _).trans_le
      (abs_kernel_product_le (hp0 s hs) (hK s hs).1 (hK s hs).2 (hf s hs))
  have hint := intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all _ (fun s hs => hpoint s ⟨hs.1.le, hs.2⟩)) (hm.mul_const (M / 2))
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_mul_const] using hint

theorem weighted_mass_mono {a b c d : ℝ} {p E : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) :
    (∫ s in c..d, |E s| / p s) ≤ ∫ s in a..b, |E s| / p s := by
  exact intervalIntegral.integral_mono_interval hac hcd hdb
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _
      (fun s hs => div_nonneg (abs_nonneg _) (hp0 s ⟨hs.1.le, hs.2⟩).le)))
    ((hE.abs.div hp (fun s hs => (hp0 s hs).ne')).intervalIntegrable_of_Icc
      (hac.trans (hcd.trans hdb)))

theorem abs_terminalValue_le {a b x M δ : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hM : 0 ≤ M) (hbound : ∀ s ∈ Icc a b, |f s| ≤ M)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) (hx : x ∈ Icc a b) :
    |terminalValue p E f a b x| ≤ (δ / 2) * M := by
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have hK : ∀ s ∈ Icc x b, 0 ≤ terminalKernel p a x s ∧
      terminalKernel p a x s ≤ 1 / (2 * p s) :=
    fun s hs => terminalKernel_bounds
      (monotoneOn_action p hp (fun t ht => (hp0 t ht).le) hx (hsub hs) hs.1)
      (hp0 s (hsub hs))
  have hi := abs_integral_kernel_le hx.2 (hp.mono hsub) (hE.mono hsub)
    (fun s hs => hp0 s (hsub hs)) hK (fun s hs => hbound s (hsub hs))
  have hm := (weighted_mass_mono hx.1 hx.2 le_rfl hp hE hp0).trans hmass
  rw [terminalValue_eq_integral hp hE hf hp0 hx]
  exact hi.trans ((mul_le_mul_of_nonneg_right hm (div_nonneg hM zero_le_two)).trans_eq
    (by ring))

theorem abs_initialValue_le {a b x M δ : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hM : 0 ≤ M) (hbound : ∀ s ∈ Icc a b, |f s| ≤ M)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) (hx : x ∈ Icc a b) :
    |initialValue p E f a x| ≤ (δ / 2) * M := by
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hK : ∀ s ∈ Icc a x, 0 ≤ initialKernel p a x s ∧
      initialKernel p a x s ≤ 1 / (2 * p s) :=
    fun s hs => initialKernel_bounds
      (monotoneOn_action p hp (fun t ht => (hp0 t ht).le) (hsub hs) hx hs.2)
      (hp0 s (hsub hs))
  have hi := abs_integral_kernel_le hx.1 (hp.mono hsub) (hE.mono hsub)
    (fun s hs => hp0 s (hsub hs)) hK (fun s hs => hbound s (hsub hs))
  have hm := (weighted_mass_mono le_rfl hx.1 hx.2 hp hE hp0).trans hmass
  rw [initialValue_eq_integral hp hE hf hp0 hx]
  exact hi.trans ((mul_le_mul_of_nonneg_right hm (div_nonneg hM zero_le_two)).trans_eq
    (by ring))

theorem weighted_mass_nonneg {a b : ℝ} {p E : ℝ → ℝ} (hab : a ≤ b)
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) : 0 ≤ ∫ s in a..b, |E s| / p s := by
  exact intervalIntegral.integral_nonneg hab
    (fun s hs => div_nonneg (abs_nonneg _) (hp0 s hs).le)

end GiantVortex.FiniteWeberVolterra

end
