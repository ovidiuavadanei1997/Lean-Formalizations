module

public import GiantVortex.ScalarDriftMaximumPrinciple
public import GiantVortex.RadialLinearBarrier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive exponential supersolutions on a scalar drift half-line. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem exponential_barrier_hasDerivAt (A rate a x : ℝ) :
    HasDerivAt (fun t => A * Real.exp (-rate * (t - a)))
      (-rate * (A * Real.exp (-rate * (x - a)))) x := by
  have hd := ((((hasDerivAt_id x).sub_const a).const_mul (-rate)).exp).const_mul A
  simp only [id_eq] at hd
  convert hd using 1
  ring

theorem exponential_barrier_deriv_hasDerivAt (A rate a x : ℝ) :
    HasDerivAt (deriv (fun t => A * Real.exp (-rate * (t - a))))
      (rate ^ 2 * (A * Real.exp (-rate * (x - a)))) x := by
  have heq : deriv (fun t => A * Real.exp (-rate * (t - a))) =
      fun t => -rate * (A * Real.exp (-rate * (t - a))) :=
    funext fun t => (exponential_barrier_hasDerivAt A rate a t).deriv
  rw [heq]
  convert (exponential_barrier_hasDerivAt A rate a x).const_mul (-rate) using 1
  ring

theorem scalar_exponential_supersolution {f p V g : ℝ → ℝ} {a A rate : ℝ}
    (ha : 0 < a) (hrate : 0 < rate) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hlim : Tendsto f atTop (𝓝 0)) (hfa : f a ≤ A)
    (hV : ∀ x ∈ Ioi a, 0 < V x)
    (heq : ∀ x ∈ Ioi a, deriv (deriv f) x + p x * deriv f x - V x * f x = -g x)
    (hsup : ∀ x ∈ Ioi a,
      g x ≤ (V x + p x * rate - rate ^ 2) * (A * Real.exp (-rate * (x - a)))) :
    ∀ x ∈ Ici a, f x ≤ A * Real.exp (-rate * (x - a)) := by
  let B : ℝ → ℝ := fun t => A * Real.exp (-rate * (t - a))
  have hB : Continuous B := by dsimp only [B]; fun_prop
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-rate * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hrate))
    have ht := hexp.const_mul (A * Real.exp (rate * a))
    simp only [mul_zero] at ht
    convert ht using 1
    funext t
    dsimp only [B]
    rw [show -rate * (t - a) = -rate * t + rate * a by ring, Real.exp_add]
    ring
  have hdiff : ContinuousOn (fun t => f t - B t) (Ici a) :=
    (hf.continuousOn.mono (fun _ hx => ha.trans_le hx)).sub hB.continuousOn
  have hdiffLim : Tendsto (fun t => f t - B t) atTop (𝓝 0) := by
    simpa only [sub_zero] using hlim.sub hBlim
  have hleft : f a - B a ≤ 0 := by
    simpa only [B, sub_self, mul_zero, Real.exp_zero, mul_one, sub_nonpos] using hfa
  have hOp : ∀ x ∈ Ioi a,
      0 ≤ deriv (deriv (fun t => f t - B t)) x + p x * deriv (fun t => f t - B t) x -
        V x * (f x - B x) := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx
    have hdB := exponential_barrier_hasDerivAt A rate a x
    have hddB := exponential_barrier_deriv_hasDerivAt A rate a x
    rw [RadialOrigin.second_deriv_sub_on_positive hf
      (fun t _ => (exponential_barrier_hasDerivAt A rate a t).differentiableAt)
      hx0 hddB.differentiableAt, hddB.deriv,
      deriv_fun_sub ((hf.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hx0)) hdB.differentiableAt, hdB.deriv]
    have hh := heq x hx
    have hs := hsup x hx
    dsimp only [B]
    nlinarith only [hh, hs]
  exact fun x hx => sub_nonpos.mp
    (scalar_drift_maximum_principle_atTop hdiff hleft hdiffLim hV hOp x hx)

end GiantVortex
end
