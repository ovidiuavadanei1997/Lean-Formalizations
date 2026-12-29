module

public import GiantVortex.FiniteWeberModels
public import GiantVortex.FiniteWeberVolterraKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Literal nested model-ratio kernels and their closed Volterra formulas. -/

public section
open Set MeasureTheory Real
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberVolterra
namespace GiantVortex.FiniteWeberModelKernel

/-- The square of the literal WKB model. -/
theorem model_sq {p : ℝ → ℝ} {a σ c x : ℝ} (hp : 0 ≤ p x) :
    model p a σ c x ^ 2 = c ^ 2 / p x * exp (2 * (σ * action p a x)) := by
  simp only [model, mul_pow, inv_pow, Real.sq_sqrt hp]
  rw [← Real.exp_nat_mul]
  ring_nf

/-- The model-square ratio is an exponential primitive density times a constant. -/
theorem model_sq_ratio {p : ℝ → ℝ} {a σ c s t : ℝ}
    (hps : 0 < p s) (hpt : 0 < p t) (hc : c ≠ 0) :
    model p a σ c s ^ 2 / model p a σ c t ^ 2 =
      (exp (2 * (σ * action p a s)) / p s) *
        (p t * exp (-(2 * (σ * action p a t)))) := by
  rw [model_sq hps.le, model_sq hpt.le, Real.exp_neg]
  field_simp

/-- A primitive for the weighted action exponential on the closed interval. -/
theorem hasDerivWithinAt_exp_action_div {a b x k : ℝ} (p : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hx : x ∈ Icc a b) (hk : k ≠ 0) :
    HasDerivWithinAt (fun t => exp (k * action p a t) / k)
      (p x * exp (k * action p a x)) (Icc a b) x := by
  convert (((hasDerivWithinAt_action p hp hx).const_mul k).exp).div_const k using 1
  field_simp

/-- FTC for the literal action, allowing arbitrary closed subinterval endpoints. -/
theorem integral_symbol_exp_action {a b l r k : ℝ} (p : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b))
    (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) (hlr : l ≤ r) (hk : k ≠ 0) :
    (∫ t in l..r, p t * exp (k * action p a t)) =
      (exp (k * action p a r) - exp (k * action p a l)) / k := by
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hl.1 hr.2
  have hS : ContinuousOn (action p a) (Icc a b) :=
    HasDerivWithinAt.continuousOn (fun t ht => hasDerivWithinAt_action p hp ht)
  have hE : ContinuousOn (fun t => exp (k * action p a t)) (Icc a b) :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul hS)
  have hd : ∀ t ∈ Ioo l r, HasDerivAt (fun z => exp (k * action p a z) / k)
      (p t * exp (k * action p a t)) t :=
    fun t ht => (hasDerivWithinAt_exp_action_div p hp (hsub ⟨ht.1.le, ht.2.le⟩) hk).hasDerivAt
      (Icc_mem_nhds (hl.1.trans_lt ht.1) (ht.2.trans_le hr.2))
  simpa only [← sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    ((hE.div_const k).mono hsub) hd (((hp.mul hE).mono hsub).intervalIntegrable_of_Icc hlr)

/-- The manuscript's terminal nested model-ratio kernel is exactly the closed kernel. -/
theorem terminal_model_kernel {p : ℝ → ℝ} {a b x s : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0 < p t)
    (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) (hxs : x ≤ s) :
    (∫ t in x..s, model p a (-1) 1 s ^ 2 / model p a (-1) 1 t ^ 2) =
      terminalKernel p a x s := by
  have hsub : Icc x s ⊆ Icc a b := Icc_subset_Icc hx.1 hs.2
  have hratio : ∀ t ∈ Icc x s, model p a (-1) 1 s ^ 2 / model p a (-1) 1 t ^ 2 =
      (exp (-(2 * action p a s)) / p s) * (p t * exp (2 * action p a t)) := by
    intro t ht
    simpa only [neg_one_mul, mul_neg, neg_neg] using
      (model_sq_ratio (a := a) (σ := -1) (c := 1) (hp0 s hs) (hp0 t (hsub ht)) one_ne_zero)
  have hi : (∫ t in x..s, model p a (-1) 1 s ^ 2 / model p a (-1) 1 t ^ 2) =
      (exp (-(2 * action p a s)) / p s) *
        (∫ t in x..s, p t * exp (2 * action p a t)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr
      (fun t ht => hratio t (by simpa only [uIcc_of_le hxs] using ht))
  rw [hi, integral_symbol_exp_action p hp hx hs hxs (show (2 : ℝ) ≠ 0 by norm_num),
    terminalKernel_factorization]
  simp only [neg_mul, Real.exp_neg]
  field_simp [(hp0 s hs).ne']

/-- The manuscript's initial nested model-ratio kernel is exactly the closed kernel. -/
theorem initial_model_kernel {p : ℝ → ℝ} {a b x s : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0 < p t)
    (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) (hsx : s ≤ x) :
    (∫ t in s..x, model p a 1 (1 / 2) s ^ 2 / model p a 1 (1 / 2) t ^ 2) =
      initialKernel p a x s := by
  have hsub : Icc s x ⊆ Icc a b := Icc_subset_Icc hs.1 hx.2
  have hratio : ∀ t ∈ Icc s x,
      model p a 1 (1 / 2) s ^ 2 / model p a 1 (1 / 2) t ^ 2 =
        (exp (2 * action p a s) / p s) * (p t * exp (-2 * action p a t)) := by
    intro t ht
    simpa only [one_mul, neg_mul] using
      (model_sq_ratio (a := a) (σ := 1) (c := 1 / 2)
        (hp0 s hs) (hp0 t (hsub ht)) (by norm_num))
  have hi : (∫ t in s..x, model p a 1 (1 / 2) s ^ 2 / model p a 1 (1 / 2) t ^ 2) =
      (exp (2 * action p a s) / p s) *
        (∫ t in s..x, p t * exp (-2 * action p a t)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr
      (fun t ht => hratio t (by simpa only [uIcc_of_le hsx] using ht))
  rw [hi, integral_symbol_exp_action p hp hs hx hsx (show (-2 : ℝ) ≠ 0 by norm_num),
    initialKernel_factorization]
  simp only [neg_mul, Real.exp_neg]
  field_simp [(hp0 s hs).ne']
  ring

/-- The literal terminal nested kernel has the sharp model bound. -/
theorem terminal_model_kernel_bounds {p : ℝ → ℝ} {a b x s : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0 < p t)
    (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) (hxs : x ≤ s) :
    0 ≤ (∫ t in x..s, model p a (-1) 1 s ^ 2 / model p a (-1) 1 t ^ 2) ∧
      (∫ t in x..s, model p a (-1) 1 s ^ 2 / model p a (-1) 1 t ^ 2) ≤ 1 / (2 * p s) := by
  rw [terminal_model_kernel hp hp0 hx hs hxs]
  exact terminalKernel_bounds
    ((monotoneOn_action p hp (fun t ht => (hp0 t ht).le)) hx hs hxs) (hp0 s hs)

/-- The literal initial nested kernel has the same sharp model bound. -/
theorem initial_model_kernel_bounds {p : ℝ → ℝ} {a b x s : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0 < p t)
    (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) (hsx : s ≤ x) :
    0 ≤ (∫ t in s..x, model p a 1 (1 / 2) s ^ 2 / model p a 1 (1 / 2) t ^ 2) ∧
      (∫ t in s..x, model p a 1 (1 / 2) s ^ 2 / model p a 1 (1 / 2) t ^ 2) ≤
        1 / (2 * p s) := by
  rw [initial_model_kernel hp hp0 hx hs hsx]
  exact initialKernel_bounds
    ((monotoneOn_action p hp (fun t ht => (hp0 t ht).le)) hs hx hsx) (hp0 s hs)

end GiantVortex.FiniteWeberModelKernel
end
