module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Filter MeasureTheory
open scoped Topology

namespace GiantVortex.BPS

private theorem inverse_time {k : ℝ → ℝ} (hc : Continuous k) (hb : ∀ s, 1 / 2 ≤ k s) :
    ∃ S : ℝ ≃o ℝ, ∀ z, HasDerivAt S (k (S z))⁻¹ z := by
  let T (s : ℝ) := ∫ u in (0 : ℝ)..s, k u
  have hd (s) : HasDerivAt T (k s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hp (s) : 0 < k s := lt_of_lt_of_le (by norm_num) (hb s)
  have hm := strictMono_of_hasDerivAt_pos hd hp
  have hm' : Monotone (fun s => T s - s / 2) :=
    monotone_of_hasDerivAt_nonneg
      (fun s => (hd s).fun_sub ((hasDerivAt_id' s).div_const 2))
      (fun s => sub_nonneg.mpr (hb s))
  have hz : T 0 = 0 := intervalIntegral.integral_same
  have ht : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have := hm' hx
    dsimp only [id_eq] at this ⊢
    linarith only [this, hz]
  have hl : Tendsto T atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have := hm' hx
    dsimp only [id_eq] at this ⊢
    linarith only [this, hz]
  have htc : Continuous T := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  let e := hm.orderIsoOfSurjective T (htc.surjective ht hl)
  refine ⟨e.symm, fun z => HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (hd (e.symm z)) (hp _).ne' ?_⟩
  exact Eventually.of_forall e.apply_symm_apply

private noncomputable def γ (p : ℝ) := Real.sqrt (p ^ 2 - 1 - 2 * Real.log p)

private theorem radicand (t : ℝ) :
    Real.exp (-t) ^ 2 - 1 - 2 * Real.log (Real.exp (-t)) =
      Real.exp (-(2 * t)) - 1 + 2 * t := by
  rw [Real.log_exp, pow_two, ← Real.exp_add, show -t + -t = -(2 * t) by ring]
  ring

private theorem gamma_bounds {t : ℝ} (ht : 0 < t) :
    0 < γ (Real.exp (-t)) ∧ γ (Real.exp (-t)) ≤ 2 * t := by
  unfold γ
  rw [radicand, Real.sqrt_pos, Real.sqrt_le_iff]
  have hpos := Real.add_one_lt_exp (show -(2 * t) ≠ 0 by linarith only [ht])
  refine ⟨by linarith only [hpos], by linarith only [ht], ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * t))
    (Real.exp_pos (-(2 * t))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith only [hmul, mul_le_mul_of_nonneg_left hpos.le ht.le]

private theorem gamma_deriv {p : ℝ} (hp : 0 < p) (hg : 0 < γ p) :
    HasDerivAt γ ((p ^ 2 - 1) / (p * γ p)) p := by
  have hn := (Real.sqrt_pos.mp hg).ne'
  have h := hasDerivAt_id' p
  have hd := (((h.fun_pow 2).sub_const 1).fun_sub ((h.log hp.ne').const_mul 2)).sqrt hn
  change HasDerivAt γ (_ / (2 * γ p)) p at hd
  convert hd using 1
  norm_num
  field_simp

private theorem scalar_trajectory :
    ∃ P : ℝ → ℝ, (∀ y, 0 < P y ∧ P y < 1 ∧ 0 < γ (P y)) ∧
      (∀ y, HasDerivAt P (γ (P y) * P y) y) ∧
      Tendsto P atBot (𝓝 0) ∧ Tendsto P atTop (𝓝 1) := by
  let p (s : ℝ) := Real.exp (-Real.exp s)
  let k (s : ℝ) := Real.exp s / γ (p s)
  have hg (s) : 0 < γ (p s) := (gamma_bounds (Real.exp_pos s)).1
  have hc : Continuous k := by
    refine Real.continuous_exp.div ?_ (fun s => (hg s).ne')
    have hp : Continuous p := Real.continuous_exp.neg.rexp
    exact (((hp.pow 2).sub continuous_const).sub
      (continuous_const.mul (hp.log (fun _ => (Real.exp_pos _).ne')))).sqrt
  have hb (s) : 1 / 2 ≤ k s := by
    apply (le_div_iff₀ (hg s)).mpr
    change 1 / 2 * γ (Real.exp (-Real.exp s)) ≤ Real.exp s
    linarith only [(gamma_bounds (Real.exp_pos s)).2]
  obtain ⟨S, hS⟩ := inverse_time hc hb
  let P (y : ℝ) := p (S (-y))
  refine ⟨P, fun y => ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (Real.exp_pos _)), hg _⟩, ?_, ?_, ?_⟩
  · intro y
    have hd := (hS (-y)).comp y (hasDerivAt_neg' y)
    have h := hd.exp.fun_neg.exp
    change HasDerivAt P (P y * -(Real.exp (S (-y)) * ((k (S (-y)))⁻¹ * -1))) y at h
    convert h using 1
    change γ (P y) * P y = P y *
      -(Real.exp (S (-y)) * ((Real.exp (S (-y)) / γ (P y))⁻¹ * -1))
    rw [inv_div]
    have hn := Real.exp_pos (S (-y))
    field_simp
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.comp (S.tendsto_atTop.comp tendsto_neg_atBot_atTop)))
  · have hlim : Tendsto (fun y : ℝ => Real.exp (S (-y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (S.tendsto_atBot.comp tendsto_neg_atTop_atBot)
    simpa only [neg_zero, Real.exp_zero] using hlim.neg.rexp

theorem exists_untranslated_orbit :
    ∃ P G : ℝ → ℝ, (∀ y, 0 < P y ∧ P y < 1 ∧ 0 < G y) ∧
      (∀ y, HasDerivAt P (G y * P y) y) ∧
      (∀ y, HasDerivAt G (P y ^ 2 - 1) y) ∧
      Tendsto P atBot (𝓝 0) ∧ Tendsto P atTop (𝓝 1) ∧ Tendsto G atTop (𝓝 0) := by
  obtain ⟨P, hp, hd, hl, hr⟩ := scalar_trajectory
  refine ⟨P, γ ∘ P, hp, hd, ?_, hl, hr, ?_⟩
  · intro y
    obtain ⟨hpos, _, hg⟩ := hp y
    convert (gamma_deriv hpos hg).comp y (hd y) using 1
    field_simp
  · have ht := (((hr.pow 2).sub_const 1).sub ((hr.log one_ne_zero).const_mul 2)).sqrt
    simpa only [Function.comp_def, γ, Real.log_one, one_pow, sub_self, mul_zero,
      Real.sqrt_zero] using ht

end GiantVortex.BPS

end
