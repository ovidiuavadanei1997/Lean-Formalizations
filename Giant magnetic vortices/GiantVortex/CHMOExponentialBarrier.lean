module

public import GiantVortex.CHMOGaugePositivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential decay from an actual curvature inequality

A bounded nonnegative classical function with f'' ≥ q² f on a right
half-line lies below its decaying exponential barrier. The proof compares
against two actual exponential solutions on finite intervals, then sends
the right endpoint to infinity. No derivative endpoint or decay estimate is
assumed. This conditional estimate does not construct a CHMO orbit.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace GiantVortex.CHMOBarrier

/-- Finite-interval maximum principle for a strictly positive zeroth-order
coefficient, proved using the actual second derivative at a local maximum. -/
theorem nonpos_of_second_deriv_ge_square_mul
    {u : ℝ → ℝ} {q a b : ℝ} (hq : 0 < q) (hu : Continuous u)
    (hcurve : ∀ x ∈ Ioo a b, q ^ 2 * u x ≤ deriv (deriv u) x)
    (ha : u a ≤ 0) (hb : u b ≤ 0) : ∀ x ∈ Icc a b, u x ≤ 0 := by
  intro x hx
  by_contra hn
  have hxpos : 0 < u x := lt_of_not_ge hn
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hu.continuousOn
  have hcpos : 0 < u c := hxpos.trans_le (hmax hx)
  have hac : a < c := by
    apply lt_of_le_of_ne hc.1
    intro heq
    exact hcpos.not_ge (heq ▸ ha)
  have hcb : c < b := by
    apply lt_of_le_of_ne hc.2
    intro heq
    exact hcpos.not_ge (heq.symm ▸ hb)
  have hnonpos := CHMOGauge.second_deriv_nonpos_of_localMax
    (hmax.isLocalMax (Icc_mem_nhds hac hcb)) hu.continuousAt
  have hpos : 0 < q ^ 2 * u c := mul_pos (sq_pos_of_pos hq) hcpos
  exact hpos.not_ge ((hcurve c ⟨hac, hcb⟩).trans hnonpos)

/-- The literal two-sided finite barrier. -/
@[expose] noncomputable def boundaryBarrier (q a T c M x : ℝ) : ℝ :=
  c * Real.exp (-q * (x - a)) + M * Real.exp (q * (x - T))

theorem contDiff_boundaryBarrier (q a T c M : ℝ) :
    ContDiff ℝ 2 (boundaryBarrier q a T c M) := by
  unfold boundaryBarrier
  fun_prop

private theorem hasDerivAt_exp_shift (r a x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (r * (t - a)))
      (r * Real.exp (r * (x - a))) x := by
  have h := (((hasDerivAt_id x).sub_const a).const_mul r).exp
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

private theorem hasDerivAt_boundaryBarrier (q a T c M x : ℝ) :
    HasDerivAt (boundaryBarrier q a T c M)
      ((-q * c) * Real.exp (-q * (x - a)) +
        (q * M) * Real.exp (q * (x - T))) x := by
  have h := ((hasDerivAt_exp_shift (-q) a x).const_mul c).add
    ((hasDerivAt_exp_shift q T x).const_mul M)
  convert h using 1
  · funext t
    simp only [boundaryBarrier, Pi.add_apply]
  · ring

/-- The finite comparison function satisfies its actual linear ODE. -/
theorem second_deriv_boundaryBarrier (q a T c M x : ℝ) :
    deriv (deriv (boundaryBarrier q a T c M)) x =
      q ^ 2 * boundaryBarrier q a T c M x := by
  have hd : deriv (boundaryBarrier q a T c M) = fun t =>
      (-q * c) * Real.exp (-q * (t - a)) + (q * M) * Real.exp (q * (t - T)) :=
    funext fun t => (hasDerivAt_boundaryBarrier q a T c M t).deriv
  rw [hd]
  have h := (((hasDerivAt_exp_shift (-q) a x).const_mul (-q * c)).add
    ((hasDerivAt_exp_shift q T x).const_mul (q * M))).deriv
  calc
    _ = (-q * c) * (-q * Real.exp (-q * (x - a))) +
        (q * M) * (q * Real.exp (q * (x - T))) := h
    _ = _ := by unfold boundaryBarrier; ring

private theorem second_deriv_sub {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun t => f t - g t)) x =
      deriv (deriv f) x - deriv (deriv g) x := by
  have hd : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t :=
    funext fun t => deriv_fun_sub (hf.differentiable (by norm_num) t)
      (hg.differentiable (by norm_num) t)
  rw [hd]
  exact deriv_fun_sub (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)

/-- Actual finite comparison from the supplied curvature inequality and
boundary data; no bound on the derivative is an input. -/
theorem le_boundaryBarrier_on_Icc {f : ℝ → ℝ} {q a T M : ℝ}
    (hq : 0 < q) (hf : ContDiff ℝ 2 f)
    (hcurve : ∀ t ∈ Ioo a T, q ^ 2 * f t ≤ deriv (deriv f) t)
    (hfa : 0 ≤ f a) (hM : 0 ≤ M) (hfT : f T ≤ M) :
    ∀ x ∈ Icc a T, f x ≤ boundaryBarrier q a T (f a) M x := by
  let B : ℝ → ℝ := boundaryBarrier q a T (f a) M
  have hB : ContDiff ℝ 2 B := contDiff_boundaryBarrier q a T (f a) M
  have hineq : ∀ t ∈ Ioo a T,
      q ^ 2 * (f t - B t) ≤ deriv (deriv (fun s => f s - B s)) t := by
    intro t ht
    rw [second_deriv_sub hf hB]
    have hb : deriv (deriv B) t = q ^ 2 * B t :=
      second_deriv_boundaryBarrier q a T (f a) M t
    rw [hb]
    nlinarith only [hcurve t ht]
  have ha : f a - B a ≤ 0 := by
    dsimp only [B, boundaryBarrier]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hp := mul_nonneg hM (Real.exp_pos (q * (a - T))).le
    linarith only [hp]
  have hT : f T - B T ≤ 0 := by
    dsimp only [B, boundaryBarrier]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hp := mul_nonneg hfa (Real.exp_pos (-q * (T - a))).le
    linarith only [hfT, hp]
  have hcomp := nonpos_of_second_deriv_ge_square_mul hq
    (hf.continuous.sub hB.continuous) hineq ha hT
  intro x hx
  exact sub_nonpos.mp (hcomp x hx)

/-- A bounded nonnegative classical supersolution has the sharp exponential
upper bound. Both infinite-end derivative limits are absent from the premises. -/
theorem le_exp_of_bounded_nonneg_curvature {f : ℝ → ℝ} {q a M : ℝ}
    (hq : 0 < q) (hf : ContDiff ℝ 2 f)
    (hbound : ∀ t ≥ a, 0 ≤ f t ∧ f t ≤ M)
    (hcurve : ∀ t ≥ a, q ^ 2 * f t ≤ deriv (deriv f) t) :
    ∀ x ≥ a, f x ≤ f a * Real.exp (-q * (x - a)) := by
  intro x hx
  have hfa := (hbound a le_rfl).1
  have hM : 0 ≤ M := hfa.trans (hbound a le_rfl).2
  have hexp : Tendsto (fun T : ℝ => Real.exp (-q * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))
  have hlim : Tendsto (fun T : ℝ => boundaryBarrier q a T (f a) M x)
      atTop (𝓝 (f a * Real.exp (-q * (x - a)))) := by
    have h := (hexp.const_mul (M * Real.exp (q * x))).const_add
      (f a * Real.exp (-q * (x - a)))
    simp only [mul_zero, add_zero] at h
    convert h using 1
    funext T
    unfold boundaryBarrier
    rw [show q * (x - T) = q * x + -q * T by ring, Real.exp_add]
    ring
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop x] with T hT
  exact le_boundaryBarrier_on_Icc hq hf
    (fun t ht => hcurve t ht.1.le) hfa hM
    (hbound T (hx.trans hT)).2 x ⟨hx, hT⟩

end GiantVortex.CHMOBarrier

end
