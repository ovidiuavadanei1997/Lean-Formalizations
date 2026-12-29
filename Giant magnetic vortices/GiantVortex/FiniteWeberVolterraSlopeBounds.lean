module

public import GiantVortex.FiniteWeberVolterraSlopeKernels
public import GiantVortex.FiniteWeberVolterraBounds
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory Real
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

theorem abs_two_mul_div {P z : ℝ} (hP : 0 < P) : |(2 * P) * z| / P = 2 * |z| := by
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hP,
    mul_right_comm 2 P |z|, mul_div_cancel_right₀ _ hP.ne']

theorem abs_terminalSlope_div_le {a b x M δ : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Icc a b, |f s| ≤ M)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) (hx : x ∈ Icc a b) :
    |terminalSlope p E f a b x| / p x ≤ δ * M := by
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have hK : ∀ s ∈ Icc x b, 0 ≤ terminalSlopeKernel p a x s ∧
      terminalSlopeKernel p a x s ≤ 1 / (2 * p s) :=
    fun s hs => terminalSlopeKernel_bounds
      (monotoneOn_action p hp (fun t ht => (hp0 t ht).le) hx (hsub hs) hs.1)
      (hp0 s (hsub hs))
  have hi := abs_integral_kernel_le hx.2 (hp.mono hsub) (hE.mono hsub)
    (fun s hs => hp0 s (hsub hs)) hK (fun s hs => hbound s (hsub hs))
  have hm := (weighted_mass_mono hx.1 hx.2 le_rfl hp hE hp0).trans hmass
  have hb := hi.trans (mul_le_mul_of_nonneg_right hm (div_nonneg hM zero_le_two))
  rw [terminalSlope_eq_integral, neg_mul, abs_neg, abs_two_mul_div (hp0 x hx)]
  exact (mul_le_mul_of_nonneg_left hb zero_le_two).trans_eq (by ring)

theorem abs_initialSlope_div_le {a b x M δ : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Icc a b, |f s| ≤ M)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) (hx : x ∈ Icc a b) :
    |initialSlope p E f a x| / p x ≤ δ * M := by
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hK : ∀ s ∈ Icc a x, 0 ≤ initialSlopeKernel p a x s ∧
      initialSlopeKernel p a x s ≤ 1 / (2 * p s) :=
    fun s hs => initialSlopeKernel_bounds
      (monotoneOn_action p hp (fun t ht => (hp0 t ht).le) (hsub hs) hx hs.2)
      (hp0 s (hsub hs))
  have hi := abs_integral_kernel_le hx.1 (hp.mono hsub) (hE.mono hsub)
    (fun s hs => hp0 s (hsub hs)) hK (fun s hs => hbound s (hsub hs))
  have hm := (weighted_mass_mono le_rfl hx.1 hx.2 hp hE hp0).trans hmass
  have hb := hi.trans (mul_le_mul_of_nonneg_right hm (div_nonneg hM zero_le_two))
  rw [initialSlope_eq_integral, abs_two_mul_div (hp0 x hx)]
  exact (mul_le_mul_of_nonneg_left hb zero_le_two).trans_eq (by ring)

end GiantVortex.FiniteWeberVolterra

end
